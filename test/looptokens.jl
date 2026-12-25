# This file is a part of Julia. License is MIT: https://julialang.org/license

# Loops that jump back on a token (`Base.measure`, `Base.@decreasing`, `Core.check_descent`)

using Test

const FuelError = Core.FuelError
const Compiler = Base.Compiler

terminates(f, T) = Base.infer_effects(f, T).terminates
foldable(f, T) = Compiler.is_foldable(Base.infer_effects(f, T))
heads(code) = Any[x isa Expr ? x.head : typeof(x) for x in code]
has_token(f, T) = :fueltoken in heads(only(code_lowered(f, T)).code)
coin() = Base.inferencebarrier(true)::Bool

struct List; head; tail; end
makelist(n) = (l = nothing; for i in 1:n; l = List(i, l); end; l)

# These run in the interpreter, without inference, and in optimized code
const OPTIONS = ([:(compile=min)], [:(infer=no)], [:(infer=no), :(optimize=0)], [:(optimize=0)], [])
module_with(opts...) = (m = Module(:LoopTokens); Core.eval(m, :(using Test)); isempty(opts) || Core.eval(m, :(Base.Experimental.@compiler_options $(opts...))); m)

# a function with exactly this code
const RAW = Any[]
const RAW_TEMPLATE = only(code_lowered((v, args...) -> args, (Any, Vararg{Any})))
function codeinfo(stmts...; slots=0)
    ci = copy(RAW_TEMPLATE)
    ci.code = Any[stmts...]
    ci.ssavaluetypes = length(ci.code)
    ci.ssaflags = zeros(UInt32, length(ci.code))
    ci.debuginfo = Core.DebugInfo(:none)
    ci.slotnames = Symbol[:self, :v, :args, (Symbol(:s, i) for i in 1:slots)...]
    ci.slotflags = zeros(UInt8, length(ci.slotnames))
    return ci
end
rawcode(stmts...; slots=0) = (push!(RAW, codeinfo(stmts...; slots)); Val(length(RAW)))
raw_generator(world::UInt, source, self, v, args) = copy(RAW[v.parameters[1]])
const RAW_METHOD = Expr(:function, :(raw(v, args...)),
    Expr(:block, Expr(:meta, :generated, raw_generator), Expr(:meta, :generated_only)))
Core.eval(@__MODULE__, RAW_METHOD)
const SSA, Slot, Goto, IfNot, Return = Core.SSAValue, Core.SlotNumber, Core.GotoNode, Core.GotoIfNot, Core.ReturnNode
token() = Expr(:fueltoken)
refuel(tok, state) = Expr(:refuel, SSA(tok), state)
call(f, args...) = Expr(:call, f, args...)

@testset "order" begin
    smaller(a, b) = ccall(:jl_state_smaller, Cint, (Any, Any), a, b) != 0
    @test smaller(1, 2) && !smaller(2, 1) && !smaller(1, 1)
    @test smaller(typemax(Int), -1) # unsigned
    @test smaller((), 1) && smaller(5, (1, 1)) && !smaller((), ()) && !smaller(1, (1,)) && smaller(1, (2,))
    @test smaller((1, 9), (2, 0)) && smaller((1, 0), (1, 1)) && !smaller((1, 1), (1, 1))
    @test !smaller(1, 0x02) && !smaller(0x02, 1) # of different types with the same size
    @test smaller(nothing, List(1, nothing)) # a part, of a type of the same size
    @test smaller(Int, Vector{Int}) && smaller(Val(1), Val(2)) && !smaller(Val(2), Val(1))
    @test smaller(((1, 2),), ((1, 3),)) && !smaller(2.0, 2.0)
    @test smaller((1, "a", 1), (1, "b", 0)) === false && smaller((1, "a", 1), (1, "a", 2)) # by the types
    l = makelist(10^5)
    @test smaller(l.tail, l) && !smaller(l, l.tail) && !smaller(l, l)
    @test smaller(makelist(10^5 - 1), l) # egal, and deeper than the stack
    @test !smaller(Ref(1), Ref(2)) && !smaller(Any[1][1:0], Any[1]) # what can change
    # tuples of bits are compared directly, with the same result as their elements
    r = Ref(1)
    small = Any[(a, b) for a in (0x00, 0x01, 0xff), b in (-1, 0, 1)]
    @test all(smaller(a, b) == smaller((a..., r), (b..., r)) for a in small, b in small)
    vals = Any[1, 2, -1, 0x01, 1.0, 'a', "a", :a, nothing, (), (1,), (1, 2), l, l.tail, Int, Vector, Vector{Int}, Val(1), Ref(1), missing, true, false, big(1)]
    @test !any(smaller(a, a) for a in vals)
    @test !any(smaller(a, b) && smaller(b, a) for a in vals, b in vals)
end

@testset "check_descent" begin
    check = Core.check_descent
    @test check(5, nothing) === 5 && check(4, 5) === 4 && check((1, 9), (2, 1)) === (1, 9)
    @test_throws FuelError(5, 5) check(5, 5)
    @test_throws FuelError(nothing, 5) check(nothing, 5)
    @test_throws FuelError(nothing, nothing) check(nothing, nothing)
    @test_throws ArgumentError check(1)
    @test sprint(showerror, FuelError((1, 2), (1, 2))) ==
        "FuelError: a loop has to make its state smaller in each round, but (1, 2) is not smaller than (1, 2)"
    @test sprint(showerror, FuelError(nothing, 1)) == "FuelError: a loop goes on without fuel for its token"
    # what codegen writes out agrees with the runtime
    ok(@nospecialize(f), args...) = try f(args...); true catch e; e isa FuelError || rethrow(); false end
    compiled(a, b) = Core.check_descent(a, b)
    first_or(a, b, first) = Core.check_descent(a, first ? nothing : b)
    @noinline generic(@nospecialize(a), @nospecialize(b)) = Core.check_descent(a, Base.inferencebarrier(b))
    values(T::Type{<:Integer}) = T[0, 1, 2, typemax(T), typemax(T) - 1, typemin(T), typemin(T) + 1]
    values(T::Type{<:AbstractFloat}) = T[0.0, -0.0, 1.0, -1.0, NaN]
    sets = Any[values(T) for T in (Int8, UInt8, Int16, UInt16, Int32, UInt32, Int64, UInt64, Int128, UInt128, Float32, Float64)]
    push!(sets, [false, true], ['a', 'b'], [(a, b) for a in (0x00, 0x01, 0xff) for b in (-1, 0, 1)], [(a, (b, 1.0), c) for a in (1, 2) for b in ('a', 'b') for c in (0x1, 0x2)],
          Any[1, 0x1, (1, 2), nothing, :a, "a"], [ntuple(i -> i == k ? 1 : 0, 12) for k in 1:3], [(), ()], Union{Int,Float64}[1, 2, 1.0, 2.0])
    for vals in sets, a in vals, b in vals
        r = ok(generic, a, b)
        @test ok(compiled, a, b) == r && ok(first_or, a, b, false) == r
        @test ok(first_or, a, b, true) == (a !== nothing)
    end
    effects(T...) = Base.infer_effects(check, T)
    @test Compiler.is_foldable(effects(Int, Int)) && Compiler.is_effect_free(effects(Any, Any)) && !Compiler.is_nothrow(effects(Int, Int))
    @test Compiler.is_nothrow(effects(Int, Nothing)) && !Compiler.is_nothrow(effects(Any, Nothing)) && !Compiler.is_nothrow(effects(Int, Any))
    @test Base.infer_return_type(check, (Int, Any)) === Int && Base.infer_return_type(check, (Nothing, Int)) === Union{}
    @test Base.infer_exception_type(compiled, (Int, Int)) === FuelError
    @test Base.infer_return_type(() -> Core.check_descent(1, 2)) === Int && Base.infer_return_type(() -> Core.check_descent(2, 2)) === Union{}
end

@testset "raw code, $opts" for opts in OPTIONS
    m = module_with(opts...)
    raw = Core.eval(m, Expr(:toplevel, RAW_METHOD, :raw))
    fuelerror(f) = try f(); nothing catch e; e isa FuelError || rethrow(); (e.state, e.previous) end
    # no fuel at all, and none for the second jump
    v = rawcode(token(), nothing, IfNot(SSA(1), 2), Return(1))
    @test fuelerror(() -> raw(v)) === (nothing, nothing)
    v = rawcode(token(), refuel(1, 5), nothing, IfNot(SSA(1), 3), Return(1))
    @test fuelerror(() -> raw(v)) isa Tuple{Nothing,Any}
    v = rawcode(token(), refuel(1, 5), nothing, nothing, IfNot(SSA(1), 7), Return(1), IfNot(SSA(1), 3), Return(1))
    @test fuelerror(() -> raw(v)) isa Tuple{Nothing,Any}
    # the state has to go down
    v = rawcode(token(), refuel(1, 5), IfNot(SSA(1), 2), Return(1))
    @test fuelerror(() -> raw(v)) === (5, 5)
    # `nothing` is no state
    v = rawcode(token(), refuel(1, nothing), IfNot(SSA(1), 4), Return(1))
    @test fuelerror(() -> raw(v)) === (nothing, nothing)
    # forwards it is a jump as well
    v = rawcode(token(), refuel(1, 1), IfNot(SSA(1), 5), Return(1), Return(2))
    @test raw(v) == 2
    # two refuels are fuel for one jump
    v = rawcode(token(), refuel(1, 3), refuel(1, 2), IfNot(SSA(1), 6), Return(1), IfNot(SSA(1), 8), Return(2), Return(3))
    @test fuelerror(() -> raw(v)) isa Tuple{Nothing,Any}
    # fuel that depends on the way
    ISODD = call(GlobalRef(Base, :isodd), SSA(3))
    v = rawcode(token(), Expr(:(=), Slot(4), 10), Slot(4), ISODD, IfNot(SSA(4), 7), refuel(1, SSA(3)), Slot(4),
        Expr(:(=), Slot(4), call(GlobalRef(Core.Intrinsics, :sub_int), SSA(7), 1)), IfNot(SSA(1), 3), Return(1); slots=1)
    @test fuelerror(() -> raw(v)) isa Tuple{Nothing,Any}
    # a refuel that throws gives no fuel, and changes nothing
    v = rawcode(token(), refuel(1, 5), Core.EnterNode(7), refuel(1, 6), Expr(:leave, SSA(3)), Return(1),
        Expr(:pop_exception, SSA(3)), IfNot(SSA(1), 10), Return(1), refuel(1, 4), IfNot(SSA(1), 13), Return(1), Return(2))
    @test raw(v) == 2
    v = rawcode(token(), Core.EnterNode(7), refuel(1, 5), refuel(1, 6), Expr(:leave, SSA(2)), Return(1),
        Expr(:pop_exception, SSA(2)), IfNot(SSA(1), 10), Return(1), IfNot(SSA(1), 12), Return(1), Return(2))
    @test fuelerror(() -> raw(v)) isa Tuple{Nothing,Any}
    # A token is there from the start of the call, and made anew by its statement
    v = rawcode(Goto(3), token(), refuel(2, 1), IfNot(SSA(2), 6), Return(1), Return(2))
    @test raw(v) == 2
    v = rawcode(IfNot(SSA(2), 3), token(), refuel(2, 1), Goto(1), Return(1))
    @test fuelerror(() -> raw(v)) === (nothing, nothing)
    v = rawcode(nothing, Goto(4), token(), refuel(3, 5), IfNot(SSA(3), 7), Return(1), refuel(3, 6), Return(2))
    @test fuelerror(() -> raw(v)) === (6, 5)
end

@testset "a token is no value" begin
    define(stmts...; slots=0) = Core.eval(Module(), Expr(:toplevel, Expr(:function, :(raw(v, args...)),
        Expr(:block, Expr(:meta, :generated, Returns(codeinfo(stmts...; slots))), Expr(:meta, :generated_only))), :(raw(1))))
    ID = GlobalRef(Base, :identity)
    for bad in Any[(token(), Return(SSA(1))), (token(), call(ID, SSA(1)), Return(1)), (token(), Expr(:(=), Slot(4), SSA(1)), Return(1)),
                   (Expr(:(=), Slot(4), token()), Return(1)), (token(), refuel(1, SSA(1)), Return(1)), (token(), refuel(2, 1), Return(1)),
                   (call(ID, token()), Return(1)), (token(), call(ID, refuel(1, 1)), Return(1)), (Expr(:refuel, Slot(4), 1), Return(1)),
                   (token(), Expr(:refuel, SSA(1)), Return(1)), (Expr(:fueltoken, 1), Return(1)), (token(), Core.PiNode(SSA(1), Any), Return(1)),
                   # reading a variable can throw something else
                   (token(), refuel(1, Slot(4)), Return(1)), (token(), refuel(1, GlobalRef(Main, :not_defined_here)), Return(1))]
        @test_throws ErrorException Base.invokelatest(define, bad...; slots=1)
    end
    # what a callee returns, or a variable holds, is not one either
    @test_throws TypeError Base.invokelatest(define, call(ID, 1), IfNot(SSA(1), 1), Return(1))
    @test any(e -> e.kind == "invalid number of expression args", Compiler.validate_code(codeinfo(Expr(:fueltoken, 1), Return(1))))
end

@testset "the rule" begin
    # a token in front of the loop, by hand
    v = rawcode(token(), Slot(3), refuel(1, SSA(2)), IfNot(SSA(1), 2), Return(1))
    @test terminates(raw, (typeof(v),))
    # Code that runs forever: a token that is made in the loop
    v = rawcode(nothing, token(), refuel(2, 1), IfNot(SSA(2), 1), Return(1))
    @test !terminates(raw, (typeof(v),))
    # two jumps to one head, each with its token made in the loop of the other
    COIN = call(GlobalRef(@__MODULE__, :coin))
    v = rawcode(nothing, copy(COIN), IfNot(SSA(2), 7), token(), refuel(4, 1), IfNot(SSA(4), 1),
        token(), refuel(7, 1), IfNot(SSA(7), 1), Return(1))
    @test !terminates(raw, (typeof(v),))
    # "not between the target and the jump" is not enough
    v = rawcode(token(), Goto(4), IfNot(SSA(4), 1), token(), refuel(1, 1), refuel(4, 1), IfNot(SSA(1), 3), Return(1))
    @test !terminates(raw, (typeof(v),))
    # neither is "in a block that dominates the target": it has to stand in front of that
    v = rawcode(Goto(3), Goto(3), token(), refuel(3, 1), IfNot(SSA(3), 2), Return(1))
    @test !terminates(raw, (typeof(v),))
    # `goto` itself, and a handler in front of what throws
    self() = (@label a; @goto a)
    @test !terminates(self, ())
    @test !terminates(raw, (typeof(rawcode(nothing, Goto(2), Return(1))),))
    v = rawcode(Goto(3), Expr(:pop_exception, SSA(3)), Core.EnterNode(2), call(GlobalRef(Base, :error), "again"), Expr(:leave, SSA(3)), Return(1))
    @test !terminates(raw, (typeof(v),))
end

const while_programs = quote
    const FuelError = Core.FuelError
    throws(f) = try f(); false catch e; e isa FuelError || rethrow(); true end

    function mygcd(a, b)
        Base.@decreasing abs(b) while b != 0
            a, b = b, rem(a, b)
        end
        return abs(a)
    end
    function two_states(n, m)
        k = 0; i = n; j = m
        Base.@decreasing (i, j) while i > 0
            if j > 0
                j -= 1
            else
                i -= 1; j = m
            end
            k += 1
            i == 7 && continue
        end
        return k
    end
    stuck(n) = (Base.@decreasing n while n > 0; end; n)
    grows(n) = (i = 1; Base.@decreasing i while i < n; i += 1; end; i)
    upto(n) = (i = n - 5; k = 0; Base.@decreasing n - i while i <= n; i += 1; k += 1; end; k)
    struct List; head; tail; end
    makelist(n) = (l = nothing; for i in 1:n; l = List(i, l); end; l)
    len(l) = (n = 0; Base.@decreasing l while l !== nothing; l = l.tail; n += 1; end; n)
    keeps_catching(n) = (k = 0; for i in 1:n; k += 1; try; Base.@decreasing 1 while true; end; catch; end; end; k)
    nested_while(n) = (s = 0; i = n; Base.@decreasing i while i > 0; j = i; Base.@decreasing j while j > 0; j -= 1; s += 1; end; i -= 1; end; s)
    unknown(n) = (Base.@decreasing nothing while n > 0; n -= 1; end; n)
    function sometimes(n, known) # a round of which nothing is known is not compared
        k = 0
        Base.@decreasing (known[k + 1] ? n - k : nothing) while k < n
            k += 1
        end
        return k
    end
    function labeled(n)
        i = 0
        Base.@decreasing n - i @label outer while i < n
            i += 1
            for j in 1:n
                j == 2 && continue outer
                i == 4 && break outer
            end
        end
        return i
    end
    # without a state
    le(i, n) = (k = 0; Base.@decreasing while i <= n; i += 1; k += 1; end; k)
    gt(i, n) = (k = 0; Base.@decreasing while i > n; i -= 1; k += 1; end; k)
    ne(i, n, d) = (k = 0; Base.@decreasing while i != n; i += d; k += 1; end; k)
    halve(n) = (k = 0; Base.@decreasing n while n > 0; n >>= 1; k += 1; end; k)
    primitive type UInt24 <: Unsigned 24 end # its size is that of 32 bits
    UInt24(x::Int) = Core.Intrinsics.trunc_int(UInt24, x)
    down24(n) = (k = 0; Base.@decreasing (n, 1) while n !== UInt24(0); n = Core.Intrinsics.sub_int(n, UInt24(1)); k += 1; end; k)
    popall(v) = (k = 0; Base.@decreasing while length(v) > 0; pop!(v); k += 1; end; k)
    andalso(v, x) = (i = 1; Base.@decreasing while (true && i <= length(v)) && v[i] != x; i += 1; end; i)
    once_each(n) = (calls = 0; f() = (calls += 1); Base.@decreasing while f() < n; end; calls)
end
const run_while_programs = quote
    @test mygcd(1071, 462) == 21 && mygcd(-12, 18) == 6 && two_states(3, 4) == 15
    @test throws(() -> stuck(3)) && stuck(0) == 0
    @test throws(() -> grows(5)) && unknown(5) == 0
    @test upto(10) == 6 && throws(() -> upto(typemax(Int))) # it would run forever
    @test len(makelist(1000)) == 1000
    @test keeps_catching(10) == 10 && nested_while(4) == 10 && labeled(6) == 4
    @test sometimes(4, [true, false, false, true]) == 4
    @test le(3, 7) == 5 && le(8, 7) == 0 && le(0x03, 7) == 5 && throws(() -> le(typemax(Int) - 1, typemax(Int))) && gt(5, -5) == 10
    @test ne(0, 5, 1) == 5 && ne(5, 0, -1) == 5 && ne(typemin(Int8), typemin(Int8) + Int8(3), Int8(1)) == 3 && throws(() -> ne(0, 5, 2))
    # a signed and an unsigned side
    @test le(-3, UInt(2)) == 6 && gt(3, UInt(1)) == 2 && ne(Int32(-1), UInt32(1), Int32(1)) == 2 && ne(UInt32(1), Int32(4), 0x00000001) == 3
    # a variable that changes its type
    @test gt(Int8(4), 0x01) == 3 && le(Int32(1), Int32(3)) == 3 && gt(0x05, 0x02) == 3
    @test halve(100) == 7 && halve(Int8(100)) == 7 && halve(0xc8) == 8 && down24(UInt24(5)) == 5
    @test popall([1, 2, 3]) == 3 && andalso([5, 6, 7], 6) == 2 && andalso([5, 6, 7], 0) == 4 && once_each(3) == 3
    @test_throws ArgumentError le(1.0, 3.0)
end
@testset "while, $opts" for opts in OPTIONS
    m = module_with(opts...)
    Core.eval(m, while_programs)
    Core.eval(m, run_while_programs)
end

@testset "@decreasing" begin
    decreasing(ex) = macroexpand(@__MODULE__, ex)
    @test_throws ArgumentError decreasing(:(Base.@decreasing n (for i in 1:3; end)))
    @test_throws ArgumentError decreasing(:(Base.@decreasing n))
    @test_throws ArgumentError decreasing(:(Base.@decreasing while true; end))
    @test_throws ArgumentError decreasing(:(Base.@decreasing while f(n); end))
    ex = Base.remove_linenums!(decreasing(:(Base.@decreasing n - i while i < n; i += 1; end)))
    @test string(ex) == "Base.@decreasing n - i while i < n\n    i += 1\nend"
    # The state is computed at the start of a round, so nothing can jump past that
    err = try
        Core.eval(Module(), :(function f(c, n)
            i = 0
            c && @goto behind
            Base.@decreasing n - i while i < n
                i += 1
                @label inside
                i += 1
            end
            return i
            @label behind
            @goto inside
        end))
    catch err; err; end
    @test occursin("cannot goto label", sprint(showerror, err)) && occursin("inside `@decreasing` loop", sprint(showerror, err))
    # out of it, and from one place in it to another one, it can
    within = Core.eval(Module(), :(function f(n)
        i = k = 0
        Base.@decreasing n - i while i < n
            i += 1
            @label again
            k += 1
            Base.@decreasing 3 - k % 3 while k % 3 != 0; k += 1; k > 100 && @goto out; end
            k % 2 == 0 && @goto again
        end
        @label out
        return (i, k)
    end))
    @test Base.invokelatest(within, 5) == (5, 27)
end

@testset "@decreasing at top level" begin
    m = Module()
    @test Core.eval(m, :(n = 3; Base.@decreasing n while n > 0; global n -= 1; end; n)) == 0
    @test_throws FuelError Core.eval(m, :(n = 3; Base.@decreasing n while n > 0; end; n))
    @test Core.eval(m, :(n = 3; Base.@decreasing while n + 0 > 0; global n -= 1; end; n)) == 0
    @test !any(name -> occursin("##", string(name)), names(m; all=true)) # its variables are no globals
end

# The other lowering (JuliaLowering is the default, but Base itself is lowered by this one)
if get(ENV, "JULIA_USE_FLISP_LOWERING", "") != "true"
    @testset "flisp lowering" begin
        cmd = addenv(`$(Base.julia_cmd()) --startup-file=no --depwarn=error $(@__FILE__)`, "JULIA_USE_FLISP_LOWERING" => "true")
        @test success(pipeline(cmd; stdout, stderr))
    end
end
