# A one-dimensional first-failure test for every prior mean

Liuning Peng (@Magicalliuning), with OpenAI Codex. 29 December 2026. Partial progress on [Berry's finite-horizon conjecture](README.md). The new recursion preserves the optimal action including ties. The comparison after a failure below is an open sufficient condition.

## A score with the same decision rule

Let $A^+$ and $A^-$ be the ordinary posteriors after success and failure. Put $x=\mu(A)$ and $y=\mu(B)$. Use $G_n(A,B)$ for the original advantage of pulling $A$ with $n+1$ total pulls. The score $R_N$ and its positive difference $S_N$ below use **total** pulls $N$. Define $R_0=1$ and iterate

$$
S_N(A,B)=[R_N(A,B)-R_N(B,A)]_+,\qquad
R_{N+1}(A,B)=x R_N(A^+,B)+(1-x)S_N(A^-,B).
$$

[Runs.lean](Runs.lean) and [Pivot.lean](Pivot.lean) prove

$$
G_n(A,B)\ge0 \iff R_{n+1}(A,B)\ge R_{n+1}(B,A)
$$

for every $n\ge0$ and all positive real beta parameters. Applying the equivalence in both orders preserves ties. The score difference and the original advantage need not coincide.

**Proof.** Start instead with $S_0=0$ and $S_{n+1}(A,B)=[G_n(A,B)]_++y S_n(A,B^+)$. Define $R$ by the recursion above, using this $S$. By exchange and strict monotonicity, positivity of $G_n(A,B^+)$ implies positivity of $G_{n+1}(A,B)$. Thus $S_{n+1}(A,B)>0$ exactly when $G_n(A,B)>0$.

Let $C_n=R_n-S_n$ and $P_n(A,B)=x[G_n(A^+,B)]_++(1-x)[G_n(A^-,B)]_+$. Expansion gives

$$
\begin{aligned}
C_{n+2}(A,B)={}&P_n(A,B)-[G_{n+1}(A,B)]_+\\
 &+y C_{n+1}(A,B^+)+x C_{n+1}(A^+,B)-xy C_n(A^+,B^+).
\end{aligned}
$$

The first line is the minimum of $P_n(A,B)$ and $P_n(B,A)$ by the exchange identity. The rest is symmetric by induction. The initial values are $C_0=1$ and $C_1=\min(x,y)$. Symmetry of $C_n$ proves that the difference of the scores equals the difference of the two $S_n$ terms. At least one of those terms vanishes. This proves both the clipped formula and the claimed equivalence.

## A comparison with an untouched rival

Let $X_r=(pr,(1-p)r)$ for $0<p<1$, $0<s<t$. Put $A=X_t$ after $i$ successes and $C=X_s$ after $i$ successes, with $B=X_s$ and $D=X_t$ both fresh. Define

$$
M=S_h(A^-,B),\quad L=S_h(C^-,D),\quad W=R_h(A^+,B).
$$

[Solo.lean](Solo.lean) proves that any least equal-mean counterexample at index $n$ forces a pair $h+i=n$ with $i\ge1$, $h\ge2$, $(i+1)(1-p)>1$, $\mu(A^-)>p$, $0<M<W$, and

$$
(1-\mu(C))(M-L)>(\mu(C)-\mu(A))(W-M).
$$

Indeed follow only success updates while the lower-mass assignment has smaller score. The score at zero remaining pulls is constant. At the last strict comparison the success child is already ordered, so subtracting the two recursions gives the displayed inequality. The shorter-horizon conjecture forces the mean restriction on the failed arm. At $h=1$ the posterior means themselves exclude the strict comparison. The opposing arm never changes during this descent.

For a fixed $n$ this test uses one integer $i$ and no opponent count. In [the earlier test](allowance.md) the positive parts were taken on ordinary gaps, and eliminating the opponent count required $np\le1$. Here the score $R$ incorporates all possible strings of opponent successes through $S$. The new test applies for every $p$.

In [Pivot.lean](Pivot.lean), `sufficient` proves that excluding these inequalities suffices for the entire conjecture. A pair satisfying them would challenge this proof route. To refute the original, the [signed transition](finalstep.md) must still occur. The theorem `exact_remaining` keeps that condition and the posterior count restriction to give an equivalence.

## Credits and replay

The exchange identity and monotonicity arguments use R3 and [TommyMaHaoKun's posterior comparisons](https://github.com/TommyMaHaoKun/Quod-Erat-Demonstrandum-ex-Machina/tree/bf5dc86a8bad289c1ca86c504cbbdbe95994c94b/indifference-test-for-berrys-bandit-conjecture/crossing). Earlier first-failure criteria include [JasonZhu314's note 3251680](https://lefttosolve.com/api/desk/board?problem=finance-berry-two-armed-bandit&since=3251679) and the final proposition in the cited paper. [EugeneDraitsev's note 3168861](https://lefttosolve.com/api/desk/board?problem=finance-berry-two-armed-bandit&since=3168860) compares stopped histories. This development uses a symmetric remainder and a score recursion to absorb opponent success histories. See the [main note](README.md) for version-pinned reproduction. No claim of priority or of a solution to the unrestricted problem.
