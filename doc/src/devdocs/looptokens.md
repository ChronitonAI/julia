# Loops that end

Inference concludes `:terminates` for a loop if each jump back is on a *token* that was made in
front of the loop. It does not have to believe anything about the loop for that. Whether the loop
really makes progress is checked at run time.

## The rule

A token is no value. It is two hidden cells of the frame, the last *state* and one bit of *fuel*,
and only these three statements of lowered code can name it (other code is refused when it is
defined):

 1. `%t = Expr(:fueltoken)` makes the token anew, without a state and without fuel. That is also how
    it is at the start of the call, so code that jumps past this statement does no harm.
 2. `Expr(:refuel, %t, state)` compares the state with the last one, by an order that has no
    infinite descending chain (`src/wellfounded.c`), and throws a `Core.FuelError` if it is not
    smaller. Otherwise it replaces the last state and gives fuel. The first state is free. The
    state has to be an SSA value or a constant, since reading a variable could throw something else.
 3. `GotoIfNot(%t, dest)` always jumps, and uses up the fuel. If there is none, it throws.

A jump back to the statement `h` leaves `:terminates` alone if it is on a token that is made by a
statement in front of `h`, by the order of the statements. That is enough for any control flow. If
a call ran forever, let `h` be the first of the statements that run infinitely often. From some
point on it is only reached by jumps back, on tokens that were made in front of it, before that
point. These are finitely many, so one of them is used infinitely often, and then it is refueled
infinitely often, with ever smaller states, which cannot be.

What is thrown and caught does not matter: a `refuel` that throws changes nothing, and a jump that
throws does not jump. An inner loop needs a token of its own, made in each round of the outer loop,
since its states start high again.

`:terminates` then means that the call ends, not that it ends soon. An unused call is removed, but the
compiler does not evaluate one: for `v ? simulate(10^15) : 0` it would run the simulation, although the
program does not. So a loop with a token taints another effect, `noloop`, which `Compiler.is_foldable`
asks for (`Base.infer_effects` shows this as `?t`). `Base.@assume_effects :terminates_locally` says both,
that a loop ends and that the compiler may run it.

## `for` and `while`

`for x in itr; body; end` is lowered to

```
    next = iterate(itr)
    goto exit if next === nothing
    %tok = fueltoken
 head:
    (x, %st) = next
    body
    left = measure(itr, %st)          # before the step: a stateful iterator changes in it
    next = iterate(itr, %st)
    goto exit if next === nothing
    goto head if left === nothing     # a plain jump, about which nothing is known
    %m = left
    refuel %tok %m
    goto head if not %tok
 exit:
```

[`Base.measure`](@ref) is `nothing` for an iterator that has no method for it. That is known from the
types in ordinary code, so inference removes one of the two jumps, and without a measure nothing is
left of the token. A method that gives a wrong measure makes the loop throw; it cannot make inference
wrong.

In Base ranges with step one of machine integers have a measure, tuples, `Memory`, and `enumerate`, `zip` and
generators if what they iterate over has one. A `Vector` has none, because the body of the loop may
`push!` to it, but `eachindex` of it does.

[`Base.@decreasing`](@ref) does the same for a `while` loop. Its state is computed behind the condition,
at the start of each round, and compared at the end. `@goto` can leave such a loop, but not enter it.

## In the compiler

Tokens exist in lowered code only. When inference is done, `convert_loop_tokens!`
(`Compiler/src/ssair/looptokens.jl`) makes the last state an ordinary variable, and `refuel` becomes

```
    last = Core.check_descent(%m, last)
```

a builtin that returns its first argument, or throws if that is not smaller than the second one (which
is `nothing` at first). The jump becomes a plain one. The fuel does not appear if each jump on the
token has a `refuel` in front of it in the same block, as in the code above; otherwise it is another
variable. So inlining and the other passes do not have to know about tokens, and an inlined callee
brings its variables along.

### When the check goes away

A `check_descent` that may throw would cost every loop its `:nothrow`, and it stops the loop from being
vectorized. `descent_elim_pass!` (`Compiler/src/ssair/descent.jl`) runs at the end of the optimizer
and deletes each check that never throws. It writes the state of a round in terms of the variables
of the round before, collects the branches that were passed in both rounds, and asks whether these
leave a way for the new state not to be smaller. This is about numbers modulo `2^n`, so wrap-around is
part of the question: for `while i <= n; i += 1; end` the answer is no, since for `n == typemax(Int)` that
loop does go on forever, and the check finds it. (Write `while i < n`, or let `i` be of a wider type than `n`.)

Inference has recorded what the function throws apart from its checks. If none is left, that becomes
its exception type, and `:nothrow` is as it would be without tokens.

If the check of an ordinary loop stays, then its `measure` or its state may be written in such a way
that the compiler has to know something that is only in the head of the programmer. What helps:
let the condition of the loop be about the same variable as the state, count down instead of up,
and do not compute the next state in a function that is not inlined.

The interpreter keeps the two cells in the place for the value of the statement `%t`, and code that is
compiled without inference has them on the stack.
