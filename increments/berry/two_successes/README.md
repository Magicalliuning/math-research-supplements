# Comparing a fresh rival after the first success

Liuning Peng (@Magicalliuning), 30 December 2026. Mathematical development and Lean proofs with OpenAI Codex. Partial progress on [Berry's conjecture B](https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html).

## Scope

Write $n+1$ for the finite, undiscounted horizon. Take any positive real Beta parameters $(a,b),(c,d)$ with $a+b\le c+d$ and $a/(a+b)\ge y=c/(c+d)$. The first arm is optimal whenever

$$ny\le2\qquad\text{and}\qquad \big[c\le1\ \text{or}\ (c-1)(d+n-2)\le2\big].$$

The instance $n=100$, $(a,b)=(1.01,49\cdot1.01)$ and $(c,d)=(1.011,49\cdot1.011)$ attains $ny=2$ with $c>1$. This is an exact instance of the general proof. The uniform result for $ny\le1$ with no extra restriction is due to [JonRad2001](https://github.com/lefttosolve2/open-math-agents/pull/405248).

## The comparison

Write $s_A$ and $p_A$ for the mass and mean of $A$. Let $G_h(A,B)$ be the signed advantage of starting on $A$, $J_h=[G_h]_+$ and $F_h=[-G_h]_+$. Fix equal means $p$ and initial arms $X,Y$ of masses $s\le t$. For identical records of $i$ draws, write $B,C$ for the corresponding posteriors of $X,Y$. At least one success has appeared. The centered count $e_C=C.a-p s_C$ is nonnegative and equals $e_B$. On the history of just this one arm, compare

$$J_h(C,X)\le J_h(B,Y).$$

For the success child the induction applies and the larger-mass arm has lower mean. A failure that first takes $e_C$ below zero occurs after more than $1/p$ draws. Since $np\le2$, the remaining horizon is short enough for [the finite-range theorem in R3](https://github.com/lefttosolve2/open-math-agents/pull/386835) to force the corresponding positive part to vanish.

After a rival success both arms have a success. Apply the signed comparison twice with the common intermediate pair $B,X^+$. For the remaining case the fresh rival itself has a **strict** advantage after failure, $G_m(Y^-,B)>0$. It suffices that

$$p_B F_m(Y,B^+)+(1-p_B) F_m(Y,B^-)\le p_Y J_m(Y^+,B).$$

Indeed the left side is the expected positive contribution of the observed arm, and the right side is covered by the fresh rival's success term in the other assignment. No decision is fixed by hand at a tie.

## A potential inequality

For arms $A,B$ compare the loss $F_m$ at adjacent posteriors. The potential of JonRad2001 uses three terms. Changing the coefficient of $F_m(A^-,B)$ to $1+1/s_A$ gives

$$K_m=F_{m+1}(A,B)-(1+1/s_A)F_m(A^-,B)+p_A F_m(A^+,B).$$

Let $T_m$ replace the first term of $K_m$ by $N_m-p_A J_m(A^+,B)$ where $N_m$ is the expected negative part after observing $B$. The exchange identity gives the exact recursion

$$
\begin{aligned}
T_{m+1}={}&E_B K_m(A,B')\\
&-(1+1/s_A)\{J_{m+1}(A^-,B)-(1-p_{A^-})J_m(A^{--},B)\}\\
&-p_A p_{A^+}\{J_m(A^{++},B)-J_m(A^{+-},B)\}.
\end{aligned}
$$

The two subtracted terms are nonnegative by induction and coordinate ordering. At the terminal comparison the potentially positive expression, multiplied by $s_A(s_A+1)$, is bounded above by

$$[s_A(A.a-1)-1]p_B-(A.a)^2$$

when $p_A\le p_B$. The opposite mean order costs no positive term. This yields the sufficient bound $(A.a-1)(A.b+m-1)\le2$ for $A.a\ge1$. When $A.a\le1$ the original coefficient $1+p_A$ and a separate terminal comparison suffice at every horizon. At the initial axis application the number $m$ is at most $n-1$. If the observed opponent has smaller mass, strong induction on the horizon covers the sign directly.

## Open comparisons

The procedure yields a necessary event for any negative comparison with $ny\le2$. It involves an arm that remains strictly preferable after its own failure but loses after its rival's success. Proving the weighted inequality there would settle this range. A failure of this auxiliary inequality by itself would leave the original question open.

For $ny>2$, the step called H3 checks an ordinary exchange inequality at a possible reversal. With $ny\le2$ completely settled, this late comparison would be equivalent to the remaining full problem. The conditional implications and their scope are explicit in the Lean statements.

## Sources

The work builds on the [low-mean proof](https://github.com/lefttosolve2/open-math-agents/pull/405248), the [earlier common-opponent comparison](../posterior/README.md), [PythonProgrammer77's rare-success approach](https://gist.github.com/PythonProgrammer77/6cece5a7d8e8d04f57fcdd5776b454e4), and the exchange and order results of TommyMaHaoKun and JasonZhu314. See [Berry (1972)](https://doi.org/10.1214/aoms/1177692553), [Zhang and Wu (2023)](https://doi.org/10.3390/math11030733), and [Rishi Popawala's investigations](https://github.com/Rishi0507/berry-bandit-conjecture-1972). [Counterexamples to the repair of Conjecture C](https://github.com/JonRad2001/berry-conjecture-c) rule out stronger unrestricted monotonicity assumptions. No such assumption is used here. No claim of priority.

## Replay and exact statements

With Lean 4.33.1 and matching Mathlib on the search path, run `bash check.sh fresh` here. The replay uses the pinned upstream definitions and the two accepted proofs from the [posterior comparison](../posterior/README.md). Only the combined unit [AllGates.lean](AllGates.lean) of the present directory is then compiled. In particular, there is no import of the earlier version of `Room`, which had one more hypothesis. The new proof uses the finite-range theorem at the first crossing.

The principal unconditional declarations are `unit_gain`, `unit_double`, `interval_gain`, `double_real`, `widened_example` and `first_contact` in the namespace `BerryBuffer`. The threshold comparison `gate_double` in the same namespace is **conditional** on `ContactRule`. It is an additional sufficient test. The final equivalence `sliced_iff` keeps the entire early interval and the late reversal condition. See the [author replay](verification.txt). No platform verdict is implied.
