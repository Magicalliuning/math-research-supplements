# Finite algebraic tests on each rational ray

Liuning Peng (@Magicalliuning), 29 December 2026. Mathematical development, drafting and Lean proofs with OpenAI Codex. This is a reduction. The full conjecture remains open in this work.

## Result

Fix $n+1$ pulls, a rational prior mean $0<p<1$ and a rational concentration ratio $r>1$. Let $G_n(s)$ be the advantage of starting with the arm of mass $s$ rather than the arm of mass $rs$ at that same mean. [RayFinite.lean](RayFinite.lean) proves that checking every positive real scale is equivalent to a **finite list of midpoint comparisons** for these fixed parameters.

The endpoints come from nonzero rational polynomials of degree at most $2n-1$. They are exact action ties in the interval $[1/(2n),(n-4)/(r-1)]$. Only adjacent endpoints need to be compared. At $n=0$ the gap vanishes and the list is empty. A real endpoint can be irrational. A whole interval of ties need not be enumerated.

* `finite_test` proves existence of a finite polynomial family, finiteness of the selected ties and the fixed-ray equivalence. `test_iff` applies to **every** family satisfying the stated degree and representation conditions.
* `original_iff_finite` proves both directions for the full problem of [Berry](https://doi.org/10.1214/aoms/1177692553), including unequal means. The remaining quantifiers cover every horizon and every rational ray. The proof uses the [earlier ray reduction](../README.md), where the two outside regions are already proved.
* The Lean result is a finiteness theorem. This folder contains no numerical root isolation, exhaustive enumeration or claim of a single finite check across all rays.

## Degree bound

For a history $A$ let $j$ be its observation count, $w$ its success count and $c>0$ its rational initial scale factor. Its current mass is $m_A=cs+j$. Set $d_A=1$ if $j=0$ and $d_A=m_A$ otherwise. Multiplication of its current success probability by $d_A$ gives $u_A=pd_A+w-pj$. The failure analogue is $d_A-u_A$. Put

$$D_n(A)=d_A\prod_{k=1}^n(m_A+k).$$

[RayScale.lean](RayScale.lean) proves the positivity and update rules. Multiply the signed action gap at $A,B$ by $D_n(A)D_n(B)$. At $n=0$ its numerator is $(w_A-pj_A)d_B-(w_B-pj_B)d_A$. Only linear terms remain. At the next step the first contribution is

$$(m_B+n+1)\left(u_A[K_n(A^+,B)]_++(d_A-u_A)[K_n(A^-,B)]_+\right),$$

where $K_n$ denotes the weighted gap. Subtract the expression with arms exchanged. This is [Numerator.lean](Numerator.lean), using the exchange identity of [R3](https://github.com/lefttosolve2/open-math-agents/pull/386835) by JasonZhu314 after TommyMaHaoKun.

A positive part selects either the current polynomial or zero. By induction the resulting finite family has degree bound $2n+e_A+e_B-1$ truncated at zero, where $e_A$ is zero for a fresh arm and one otherwise. Both arms are fresh at the root, giving $2n-1$. The argument treats all changes of optimal action.

## Why finitely many roots suffice

[Pieces.lean](Pieces.lean) and [Boundary.lean](Boundary.lean) handle a possible zero polynomial in the family. At a zero of the weighted gap, each nonzero polynomial which fails to vanish there stays separated from the gap in a neighborhood by continuity. If all nonzero polynomials fail to vanish there, finiteness gives a common neighborhood on which the gap must be identically zero. Consequently each endpoint of an open interval of strict negativity is a root of a **nonzero** member.

Keep just such candidate roots that are ties in the stated interval. Every negative component would have two adjacent selected endpoints and a negative midpoint. Conversely any failed comparison is itself a counterexample. No derivative or regularity of the optimal policy is assumed.

See also [Zhang and Wu](https://doi.org/10.3390/math11030733), [JasonZhu314's polynomial representation](https://lefttosolve.com/api/desk/board?problem=finance-berry-two-armed-bandit&since=3250785), and the [earlier scalar tie condition](../README.md). The present construction uses one scale variable and retains the positive parts throughout. No priority claim.

## Verification

Run `bash check.sh new-finite` from this directory with Lean 4.33.1 and matching Mathlib on the search path. The script prepares the pinned inputs of the parent proof. The [author replay](verification.txt) records the input digests and axioms. Platform review is separate.
