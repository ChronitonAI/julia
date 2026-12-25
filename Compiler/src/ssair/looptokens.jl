# This file is a part of Julia. License is MIT: https://julialang.org/license

#=
Loop tokens
===========

`%t = Expr(:fueltoken)` makes a token for a loop, `Expr(:refuel, %t, state)` throws unless `state`
is smaller than that of the last `refuel` of `%t`, and gives it fuel, which a jump `goto h if not %t`
uses up. The jump always jumps, or throws if there is no fuel. The order is `Core.check_descent`'s.
See the comment at `jl_check_descent` in builtins.c for why such a loop ends.

The token is no value: only `refuel` and a jump can name it, and these forms exist only in lowered
code. Inference sees them (`is_terminating_backedge`), and `convert_loop_tokens!` turns them into
ordinary variables when it is done.
=#

# Whether the statement `pc` makes a loop token (inference wraps what is unreachable in a `Const`)
is_fueltoken_def(code::Vector{Any}, pc::Int) =
    1 ≤ pc ≤ length(code) && (stmt = code[pc]; isexpr(isa(stmt, Const) ? stmt.val : stmt, :fueltoken))

is_fueltoken_jump(code::Vector{Any}, stmt::GotoIfNot) =
    (cond = stmt.cond; isa(cond, SSAValue) && is_fueltoken_def(code, cond.id))

# A jump back to `dest` is taken finitely often if it is on a token that is made before `dest`, by
# the order of the statements. Suppose that a call runs forever, and let `h` be the first statement
# that runs infinitely often. From some point on it is only reached by jumps back, and what stands
# before it does not run any more. So finitely many tokens pay for these jumps, one of them for
# infinitely many, but its states cannot go down forever.
is_terminating_backedge(token::Int, dest::Int) = token < dest

# The names of the variables that hold the state and the fuel of a token
const LOOP_STATE_NAME = Symbol("#loop state#")
const LOOP_FUEL_NAME = Symbol("#loop fuel#")

mutable struct LoopTokenInfo
    statetype
    has_fuel::Bool # each jump has a `refuel` in front of it, in the same block
    state::Union{Nothing,SlotNumber}
    fuel::Union{Nothing,SlotNumber}
    LoopTokenInfo() = new(Nothing, true, nothing, nothing)
end

"""
    convert_loop_tokens!(ci::CodeInfo, sv::OptimizationState) -> insertions::Union{Nothing,IdDict{Int,Vector{Any}}}

Replace the loop tokens in inferred code by variables: `%t = Expr(:fueltoken)` by `s = nothing`,
`Expr(:refuel, %t, state)` by `s = Core.check_descent(state, s)`, and the jump by a plain one. If
some jump may not have fuel, then this is another variable, with statements that have to be
inserted before those with the indices in `insertions`.
"""
function convert_loop_tokens!(ci::CodeInfo, sv::OptimizationState)
    code = ci.code
    ssavaluetypes = ci.ssavaluetypes::Vector{Any}
    tokens = nothing
    for pc = 1:length(code)
        pc in sv.unreachable && continue
        stmt = code[pc]
        if isexpr(stmt, :refuel)
            token = (stmt.args[1]::SSAValue).id
            typ = widenconst(argextype(stmt.args[2], ci, sv.sptypes, sv.slottypes))
        elseif isa(stmt, GotoIfNot) && is_fueltoken_jump(code, stmt)
            token = (stmt.cond::SSAValue).id
            typ = nothing
        else
            continue
        end
        tokens === nothing && (tokens = IdDict{Int,LoopTokenInfo}())
        info = get!(LoopTokenInfo, tokens, token)::LoopTokenInfo
        if typ !== nothing
            info.statetype = tmerge(info.statetype, typ)
        elseif info.has_fuel
            info.has_fuel = has_fuel_in_block(code, sv.cfg, token, pc)
        end
    end
    insertions = nothing
    for pc = 1:length(code)
        pc in sv.unreachable && continue
        stmt = code[pc]
        if isexpr(stmt, :fueltoken)
            info = tokens === nothing ? nothing : get(tokens, pc, nothing)
            if info === nothing
                code[pc] = nothing # nobody uses it
                continue
            end
            state, fuel = token_slots!(ci, sv, info)
            code[pc] = Expr(:(=), state, nothing)
            fuel === nothing && continue
            before = Any[Expr(:(=), fuel, nothing)]
        elseif isexpr(stmt, :refuel)
            token = (stmt.args[1]::SSAValue).id
            state, fuel = token_slots!(ci, sv, tokens[token]::LoopTokenInfo)
            check = Expr(:(=), state, Expr(:call, GlobalRef(Core, :check_descent), stmt.args[2], state))
            if ssavaluetypes[pc] === Bottom # the state is always `nothing`
                code[pc] = check
                continue
            end
            typ = argextype(stmt.args[2], ci, sv.sptypes, sv.slottypes)
            if fuel === nothing
                code[pc] = check
                ssavaluetypes[pc] = typ
                continue
            end
            before = Any[check, typ]
            code[pc] = Expr(:(=), fuel, true)
        elseif isa(stmt, GotoIfNot) && tokens !== nothing && isa(stmt.cond, SSAValue) && haskey(tokens, stmt.cond.id)
            # No edge remains that is never taken
            block = block_for_inst(sv.cfg, pc)
            if block_for_inst(sv.cfg, stmt.dest) != block + 1
                cfg_delete_edge!(sv.cfg, block, block + 1)
            end
            code[pc] = GotoNode(stmt.dest)
            ci.ssaflags[pc] |= IR_FLAG_NOTHROW
            token = (stmt.cond::SSAValue).id
            _, fuel = token_slots!(ci, sv, tokens[token]::LoopTokenInfo)
            fuel === nothing && continue
            before = Any[Expr(:call, GlobalRef(Core, :check_descent), fuel, nothing), Bool,
                         Expr(:(=), fuel, nothing), Nothing]
        else
            continue
        end
        length(before) == 1 && push!(before, Nothing)
        insertions === nothing && (insertions = IdDict{Int,Vector{Any}}())
        insertions[pc] = before
    end
    return insertions
end

function has_fuel_in_block(code::Vector{Any}, cfg::CFG, token::Int, jump::Int)
    for pc = (jump - 1):-1:first(cfg.blocks[block_for_inst(cfg, jump)].stmts)
        stmt = code[pc]
        isexpr(stmt, :refuel) && stmt.args[1] === SSAValue(token) && return true
        pc == token && return false
    end
    return false
end

# The variables for a token
function token_slots!(ci::CodeInfo, sv::OptimizationState, info::LoopTokenInfo)
    if info.state === nothing
        info.state = add_slot!(ci, sv, LOOP_STATE_NAME, info.statetype)
        if !info.has_fuel
            info.fuel = add_slot!(ci, sv, LOOP_FUEL_NAME, Union{Nothing,Bool})
        end
    end
    return info.state::SlotNumber, info.fuel
end

# These variables are `nothing` when the function is entered (see `construct_ssa!`), so a jump past the
# statement that makes the token does no harm. For the proof in builtins.c this is a token that is
# made in front of everything else.
function add_slot!(ci::CodeInfo, sv::OptimizationState, name::Symbol, @nospecialize(typ))
    ci.slotnames = push!(copy(ci.slotnames), name)
    ci.slotflags = push!(copy(ci.slotflags), 0x00)
    push!(sv.slottypes, typ)
    for state in sv.bb_states
        state === nothing || push!(state.vartable, VarState(typ, typemin(Int), #=undef=#false))
    end
    return SlotNumber(length(ci.slotflags))
end
