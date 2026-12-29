# A weighted test at the first failure

Liuning Peng (@Magicalliuning) with OpenAI Codex. 29 December 2026. This is a necessary condition for a least counterexample to [Berry's conjecture](README.md). The weighted inequality that would exclude such counterexamples remains open.

## Statement

Write $p$ for the common success probability under the priors, $u=1-p$, and $0<s<t$ for their concentrations. For $r>0$ let $X_r(i)=(pr+i,ur)$ be the posterior after $i$ successes. Use $G_h$ for the signed advantage with $h+1$ pulls available and $J_h=\max(G_h,0)$. Let $A^+$ and $A^-$ be ordinary success and failure updates. For nonnegative integers $h,i,j$, set

$$
A=X_t(i),\quad B=X_s(j),\quad C=X_s(i),\quad D=X_t(j),
$$

and write $v=\mu(A)$ and $w=\mu(C)$. Define
$$
M=J_h(A^-,B),\qquad L=J_h(C^-,D),\qquad W=J_h(A^+,B).
$$

If the full conjecture fails, take the least index $n$ of an equal-mean violation. There is a choice of $h,i,j$ with $h+1+i+j=n$ satisfying **all** of the following:

$$
\mu(B)<\mu(A^-),\qquad j<i,\qquad 1+j/s < (i+1-j)u,\qquad ju<hp,
$$
$$
M>0,\qquad (1-w)(M-L)>(w-v)(W-M).
$$

In particular, $h>0$. If $np\le1$, the inequality $j<p(j+h)\le1$ forces $j=0$. In this comparison the other arm is then untouched. This describes a witness in the Bellman recursion, not the actions of a realized optimal policy.

The factor $(w-v)/(1-w)$ equals $i(t-s)/(s(t+i))$. Thus a deficit $M-L$ can be tolerated up to this factor times $W-M$. The right side is nonnegative by coordinate monotonicity. A failure of the weighted test alone would not refute Berry. The theorem [BerryAllowance.concentrated](AllowanceTest.lean) retains the [signed action test](finalstep.md) and the [count restriction](mesh.md) for equivalence with the original problem.

## Proof

[Allowance.lean](Allowance.lean) compares the two assignments of $s,t$ along histories consisting of successes. At a node comparing the two updated first-arm gains, suppose the success child on the $C,D$ side has at least as large a gap as the success child on the $A,B$ side. Its expected positive part is then at least $wW+(1-w)L$. The $A,B$ side is exactly $vW+(1-v)M$. A strict reversal forces the displayed weighted deficit. In the absence of any such deficit, backward induction compares the entire all-success lattice. Its root contradicts a negative gap by antisymmetry. The argument uses no summation over histories.

When $M>0$, if the failed arm has smaller mass, its larger failure parameter makes it dominated after every identical continuation. Otherwise the shorter-horizon conjecture forces its mean to be higher than the opponent's. Multiplication of the positive denominators gives the count bound with $j/s$. To prove $ju<hp$, suppose instead $ju\ge hp$. The count bound then gives $(i+1)u>1+hp$. Both arms stay at or above the reference mean after every matched continuation of up to $h$ observations. Comparing first one arm and then the other gives $M\le L$, a contradiction.

## Prior work and scope

[JasonZhu314's note 3251680](https://lefttosolve.com/api/desk/board?problem=finance-berry-two-armed-bandit&since=3251679) uses a normalized first-failure test. [TommyMaHaoKun's posterior comparisons](https://github.com/TommyMaHaoKun/Quod-Erat-Demonstrandum-ex-Machina/tree/bf5dc86a8bad289c1ca86c504cbbdbe95994c94b/indifference-test-for-berrys-bandit-conjecture/crossing) give an unweighted sufficient test $L\ge M$ using a telescoping sum. The present comparison keeps the success-probability difference and only needs histories satisfying the additional restrictions. The earlier sufficient tests and this one have not been shown necessary for the conjecture itself.
