# An exact integer recurrence for the real-parameter problem

Liuning Peng (@Magicalliuning) with OpenAI Codex. 29 December 2026. This is an equivalence and a certified rejection of one sufficient test. Berry's conjecture itself remains open in this work.

## The recurrence

Write $(P,Q)=F_n^w(a,b,c,d)$ for [cell](Cell.lean), a pair of natural numbers. The positive integer $w$ is the common denominator of the four beta parameters. A success or failure increases exactly one numerator by $w$. For $s=a+b,t=c+d$ let

$$
F_0^w(a,b,c,d)=(at,cs).
$$

Write $U,V,W,Z$ for $F_n^w$ with $w$ added to $a,b,c,d$ respectively, one at a time. For a pair $E$ let $E^+=[E_1-E_2]_+$ and $E^-=[E_2-E_1]_+$. Then

$$
F_{n+1}^w=\big((t+(n+1)w)(aU^++bV^+),\quad
(s+(n+1)w)(cW^-+dZ^-)\big).
$$

[Grid.lean](Grid.lean) proves, for arbitrary positive integer inputs, that $P-Q$ as a real number equals the signed Bellman gap at parameters $(a/w,b/w,c/w,d/w)$ times

$$
\prod_{h=0}^n (s+hw)(t+hw).
$$

The proof uses the [R3 exchange identity](https://github.com/lefttosolve2/open-math-agents/pull/386835). All subtractions inside the natural-number recursion truncate at zero. The scaling identity handles both signs, including equality.

## Exact scope

[Arithmetic.lean](Arithmetic.lean), theorem `BerryGrid.grid_iff`, proves the original universal statement equivalent to

$$
\forall n\ge0,\quad\forall w,a,b,c,d\ge1,\quad
a+b<c+d,\quad ad=cb \quad\Longrightarrow\quad Q\le P .
$$

All six quantified variables here are natural numbers. Allowing **every** $w$ matters. Restricting to unit increments on integers would lose the real-parameter problem.

The forward implication specializes the original at the represented priors. Conversely, any strict equal-mean violation with ordered concentrations persists locally in the common mean and both masses by [continuity](Dense.lean). Choose nearby positive rationals for these three parameters in succession, preserving their inequalities. If the rational mean is $i/j$ and the masses are $s/u,t/v$, take $w=juv$ and the four numerators $isv,(j-i)sv,itu,(j-i)tu$. This gives a strict violating integer instance. Equal concentrations and unequal means are handled by the [original equivalence](Bridge.lean). This argument gives no finite search cutoff.

## A false strengthening

The sufficient condition `CannotRecover` from [the low-mean proof](linear.md) would preclude a positive gap after a particular failure. The unrestricted version of this condition is false. Take $n=30$, $p=1/30$, $t=3/2$. For the mass-$t$ prior after a failure and a copy after one success in thirteen observations, [Discard.lean](Discard.lean) proves

$$
G_{16}(1/20,49/20,21/20,269/20)>0.
$$

The [integer inequality](CheckCell.lean) is evaluated by Lean's kernel. The proof then uses the scaling theorem, not floating-point evaluation. The posterior first mean is lower, so this is not a violation of Berry. The hypotheses of the proved linear region are outside this example. The [weaker test](tie.md) retains the two success contributions.
