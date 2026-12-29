# Two ties on a ray suffice for Berry's conjecture

Liuning Peng (@Magicalliuning), 29 December 2026. Mathematical development, drafting and Lean proofs with OpenAI Codex.

[A finite algebraic test](finite/README.md) restricts each rational ray to adjacent tie locations among roots of nonzero rational polynomials of degree at most $2n-1$.

The remaining midpoint claim below is **equivalent to the full real-parameter conjecture**. The end regions are proved. The midpoint claim remains open here.

## The remaining test

Let $X_s=(ps,(1-p)s)$, and write $G_n(s)$ for the advantage of starting on $X_s$ against $X_{rs}$ with $n+1$ total pulls. Fix **rational** $0<p<1$ and **rational** $r>1$. Assume the first arm is optimal for every positive scale on this same ray at all shorter horizons. Take any integer $n>4$ and two **real** scales satisfying

$$\frac1{2n}\le u<v\le\frac{n-4}{r-1},\qquad G_n(u)=G_n(v)=0.$$

The only remaining assertion is

$$G_n((u+v)/2)\ge0.$$

Both endpoints compare two distinct prior concentrations. No quantization of the tie locations is assumed. When $(r-1)\ge2n(n-4)$ there cannot be two scales in the indicated interval.

## Proof of equivalence

1. [RayProof.lean](RayProof.lean) proves the two end regions in H1 of [RayReduction.lean](RayReduction.lean). At $2ns\le1$ use the [small-concentration theorem](../mass/README.md). At $s+n\le rs+4$ use the finite range from [JasonZhu314's R3](https://github.com/lefttosolve2/open-math-agents/pull/386835). Identical priors give a tie.
2. A strict violation at real $p,r$ with $0<p<1<r$ persists when $p$ and then $r$ are perturbed to nearby rational numbers, by continuity of the two action values on positive parameters. Choose a least failing horizon on that rational ray.
3. The failing scale is strictly between the two proven regions. Take the last nonnegative point on its left and the first nonnegative point on its right within the closed interval above. The two sets are compact. The intermediate value theorem forces both selected points to be zeros. The whole open interval between them has strictly negative gap, including the midpoint. The lemma `between_zeros` formalizes this step. Conversely a negative midpoint is itself an exact counterexample.
4. [RayGuard.lean](RayGuard.lean) verifies the equivalence in both directions, including the negation. The full statement follows from equal means by [survexman's R1](https://github.com/lefttosolve2/open-math-agents/pull/359781) and [chrisneeley's R1.H2](https://github.com/lefttosolve2/open-math-agents/blob/d86f59107803e37fd8d957c08a8d37e7ea4b3dbb/proofs/finance-berry-two-armed-bandit.R1.H2.lean). The other direction only specializes the original conclusion.

The reduction concerns simultaneous scaling of both priors. [TommyMaHaoKun's indifference reduction](https://github.com/lefttosolve2/open-math-agents/pull/373569) studies a different tie and an update by one observation. See [Weber](https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html) and [Berry (1972)](https://doi.org/10.1214/aoms/1177692553) for the original question. No priority claim.

## Replay

Use Lean 4.33.1 and the matching Mathlib on the search path. Run `bash check.sh new-ray` from this directory. [prepare.py](prepare.py) checks pinned file digests, removes the upstream challenge placeholder and substitutes its literal type into R1. It renames the published R1.H2 proof declaration to avoid a name collision. The submitted form of the reduction imports only R1 and Mathlib. The separate proof of its first step uses the exact proposed parent module name. Its R3 lemmas are included with changed namespace and the upstream attributions under the [Apache 2.0 license](LICENSE). This proof uses weak monotonicity from R3. The [author replay](verification.txt) is independent of platform review.
