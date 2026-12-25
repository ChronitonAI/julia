########################################
# Basic while loop
while f(a)
    body1
    body2
end
#---------------------
1   TestMod.f
2   TestMod.a
3   (call %₁ %₂)
4   (gotoifnot %₃ label₈)
5   TestMod.body1
6   TestMod.body2
7   (goto label₁)
8   (= slot₁/ core.nothing)
9   (isdefined slot₁/)
10  (gotoifnot %₉ label₁₂)
11  (goto label₁₃)
12  (= slot₁/ core.nothing)
13  slot₁/
14  (return %₁₃)

########################################
# While loop with short circuit condition
while a && b
    body
end
#---------------------
1   TestMod.a
2   (gotoifnot %₁ label₇)
3   TestMod.b
4   (gotoifnot %₃ label₇)
5   TestMod.body
6   (goto label₁)
7   (= slot₁/ core.nothing)
8   (isdefined slot₁/)
9   (gotoifnot %₈ label₁₁)
10  (goto label₁₂)
11  (= slot₁/ core.nothing)
12  slot₁/
13  (return %₁₂)

########################################
# While loop with break and continue
while cond
    body1
    break
    body2
    continue
    body3
end
#---------------------
1   TestMod.cond
2   (gotoifnot %₁ label₉)
3   TestMod.body1
4   (goto label₁₀)
5   TestMod.body2
6   (goto label₈)
7   TestMod.body3
8   (goto label₁)
9   (= slot₁/ core.nothing)
10  (isdefined slot₁/)
11  (gotoifnot %₁₀ label₁₃)
12  (goto label₁₄)
13  (= slot₁/ core.nothing)
14  slot₁/
15  (return %₁₄)

########################################
# While loop with a token
Base.@decreasing n while n > 0
    body
end
#---------------------
1   (fueltoken)
2   TestMod.>
3   TestMod.n
4   (call %₂ %₃ 0)
5   (gotoifnot %₄ label₁₅)
6   TestMod.n
7   (= slot₁/left %₆)
8   TestMod.body
9   (call core.=== slot₁/left core.nothing)
10  (call top.not_int %₉)
11  (gotoifnot %₁₀ label₂)
12  slot₁/left
13  (refuel %₁ %₁₂)
14  (gotoifnot %₁ label₂)
15  (= slot₂/ core.nothing)
16  (isdefined slot₂/)
17  (gotoifnot %₁₆ label₁₉)
18  (goto label₂₀)
19  (= slot₂/ core.nothing)
20  slot₂/
21  (return %₂₀)

########################################
# Basic for loop
for x in xs
    body
end
#---------------------
1   TestMod.xs
2   (= slot₁/ (call top.iterate %₁))
3   slot₁/
4   (call core.=== %₃ core.nothing)
5   (call top.not_int %₄)
6   (gotoifnot %₅ label₂₆)
7   (fueltoken)
8   slot₁/
9   (= slot₃/x (call core.getfield %₈ 1))
10  (call core.getfield %₈ 2)
11  TestMod.body
12  (= slot₂/left (call top.measure %₁ %₁₀))
13  (= slot₁/ (call top.iterate %₁ %₁₀))
14  slot₁/
15  (call core.=== %₁₄ core.nothing)
16  (call top.not_int %₁₅)
17  (gotoifnot %₁₆ label₂₄)
18  (call core.=== slot₂/left core.nothing)
19  (call top.not_int %₁₈)
20  (gotoifnot %₁₉ label₈)
21  slot₂/left
22  (refuel %₇ %₂₁)
23  (gotoifnot %₇ label₈)
24  (= slot₅/ core.nothing)
25  (goto label₂₇)
26  (= slot₅/ core.nothing)
27  slot₅/
28  (= slot₄/ %₂₇)
29  (isdefined slot₄/)
30  (gotoifnot %₂₉ label₃₂)
31  (goto label₃₃)
32  (= slot₄/ core.nothing)
33  slot₄/
34  (return %₃₃)

########################################
# Syntax sugar for nested for loop
for x in xs, y in ys
    x = 10 # Copy of x; does not overwrite x iteration var
end
#---------------------
1   TestMod.xs
2   (= slot₁/ (call top.iterate %₁))
3   slot₁/
4   (call core.=== %₃ core.nothing)
5   (call top.not_int %₄)
6   (gotoifnot %₅ label₅₀)
7   (fueltoken)
8   slot₁/
9   (= slot₃/x (call core.getfield %₈ 1))
10  (call core.getfield %₈ 2)
11  TestMod.ys
12  (= slot₄/ (call top.iterate %₁₁))
13  slot₄/
14  (call core.=== %₁₃ core.nothing)
15  (call top.not_int %₁₄)
16  (gotoifnot %₁₅ label₃₆)
17  (fueltoken)
18  slot₃/x
19  (= slot₆/x %₁₈)
20  slot₄/
21  (= slot₇/y (call core.getfield %₂₀ 1))
22  (call core.getfield %₂₀ 2)
23  (= slot₆/x 10)
24  (= slot₅/left (call top.measure %₁₁ %₂₂))
25  (= slot₄/ (call top.iterate %₁₁ %₂₂))
26  slot₄/
27  (call core.=== %₂₆ core.nothing)
28  (call top.not_int %₂₇)
29  (gotoifnot %₂₈ label₃₆)
30  (call core.=== slot₅/left core.nothing)
31  (call top.not_int %₃₀)
32  (gotoifnot %₃₁ label₁₈)
33  slot₅/left
34  (refuel %₁₇ %₃₃)
35  (gotoifnot %₁₇ label₁₈)
36  (= slot₂/left (call top.measure %₁ %₁₀))
37  (= slot₁/ (call top.iterate %₁ %₁₀))
38  slot₁/
39  (call core.=== %₃₈ core.nothing)
40  (call top.not_int %₃₉)
41  (gotoifnot %₄₀ label₄₈)
42  (call core.=== slot₂/left core.nothing)
43  (call top.not_int %₄₂)
44  (gotoifnot %₄₃ label₈)
45  slot₂/left
46  (refuel %₇ %₄₅)
47  (gotoifnot %₇ label₈)
48  (= slot₉/ core.nothing)
49  (goto label₅₁)
50  (= slot₉/ core.nothing)
51  slot₉/
52  (= slot₈/ %₅₁)
53  (isdefined slot₈/)
54  (gotoifnot %₅₃ label₅₆)
55  (goto label₅₇)
56  (= slot₈/ core.nothing)
57  slot₈/
58  (return %₅₇)

########################################
# Error: break outside for/while
break
#---------------------
syntax: unlabeled `break` outside of a `while` or `for` loop
@ :1
break
└───┘

########################################
# Error: continue outside for/while
continue
#---------------------
syntax: `continue` outside of a `while` or `for` loop
@ :1
continue
└──────┘

########################################
# Error: `outer` without outer local variable
let
    for outer i = 1:2
        nothing
    end
    i
end
#---------------------
syntax: `outer` annotations must match with a local variable in an outer scope but no such variable was found
@ :2
let
    for outer i = 1:2
#             ⊔
        nothing
    end

########################################
# Error: goto into a loop with a state
begin
    @goto inside
    Base.@decreasing n while n > 0
        @label inside
        n -= 1
    end
end
#---------------------
syntax: cannot goto label `inside` inside `@decreasing` loop
@ :2
begin
    @goto inside
#         └────┘
    Base.@decreasing n while n > 0
        @label inside
