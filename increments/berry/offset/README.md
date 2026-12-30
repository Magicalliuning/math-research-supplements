# A one-failure comparison for integral success differences

Liuning Peng (@Magicalliuning), 30 December 2026. Mathematical development and Lean formalization with OpenAI Codex.

Let $A=(a,b)$ and $B=(c,d)$ be positive real beta parameters. A success on $A$ gives $A^+=(a+1,b)$, and a failure gives $A^-=(a,b+1)$. Put $s=a+b$, $t=c+d$ and $y=c/t$. Let $G_m(A,B)$ denote the advantage of starting with $A$ over starting with $B$ when there are $m+1$ pulls in total. The comparison includes equality.

## Two unconditional conclusions

1. If $s\le t$ and $c-a$ is a nonnegative integer, then **at every finite horizon**

   $$G_m(A^-,B)\le G_{m+1}(A,B).$$

   There is no mean assumption here. The two sides have different horizons. This result addresses a change in the prior as well as the horizon.

2. If $c-a$ is a nonnegative integer, $y\le a/s$, and $ny\le 2$, then $G_n(A,B)\ge 0$. The mass order follows from those conditions. An example has 101 total pulls, $A=(3/2,147/2)$ and $B=(5/2,245/2)$. The means agree, $ny=2$ and $c>1$. The earlier [two-success estimate](../two_successes/README.md) does not apply to these parameters.

Both conclusions allow arbitrary positive real failure parameters. Integrality concerns only the difference of the two success parameters. See `integer_shift`, `integer_cost`, `integer_low`, and `count_example` in [FirstTools.lean](FirstTools.lean).

## Proof

Set $J=[G]_+$ and $F=[-G]_+$. In the exchange recursion a success and a failure on the first arm contribute positive parts. The two observations of the rival contribute negative parts with a minus sign. The first comparison follows by induction. In the two first-arm children only the clipped comparison of positive parts is needed. If a first-arm child still has at most as many successes as the rival, either the mass order permits induction or coordinate dominance makes the left positive part zero.

At equal success parameters a first-arm success moves it **one full success ahead**. Its failure count is no larger. Both negative contributions vanish even after a rival success. This pays for the comparison at that child. The second conclusion retains the integer count throughout the common history. If the fresh arm has more successes, the shorter induction increases only the other arm's failure count to match means. The success difference remains an integer.

For a fractional offset $0<r<1$, the remaining local comparison used here is

$$
J_m(U^-,V)\le J_{m+1}(U,V)
\quad\text{when}\quad U.a=V.a+r,\quad s_U\le s_V+1.
$$

In the Lean source this hypothesis is `Edge r`. Theorems `strip_shift` and `offset_low` are conditional for such $r$. No assertion that this test is necessary for Berry's conjecture is intended.

## Sources and replay

The [original question](https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html) is [Berry (1972), Conjecture B](https://doi.org/10.1214/aoms/1177692553). The exchange and order statements are due to TommyMaHaoKun and JasonZhu314 in [R3](https://github.com/lefttosolve2/open-math-agents/pull/386835). The earlier single-failure comparisons include our [linear bound](../linear.md), [PythonProgrammer77's argument](https://gist.github.com/PythonProgrammer77/6cece5a7d8e8d04f57fcdd5776b454e4) and [JonRad2001's proof](https://github.com/lefttosolve2/open-math-agents/pull/405248) of the full $ny\le1$ region. See also [Rishi Popawala's work on matched histories](https://github.com/Rishi0507/berry-bandit-conjecture-1972). No priority claim.

Use Lean 4.33.1 with matching Mathlib on the search path. From here run `bash check.sh new-directory`. The [author replay](verification.txt) lists the exact inputs and axiom checks. This covers the assertions above. The full finite-horizon comparison remains open here.
