# A bound for the least prime in a reduced residue class under GRH

[LeastPrimeAP.lean](GRHLeastPrimeAP/LeastPrimeAP.lean) proves that under
the Dirichlet critical-strip hypothesis, every natural modulus q ≥ 2
and every natural a coprime to q admit a prime p with

    p ≡ a (mod q),    φ(q) + 1 < p < 57648 (φ(q) log q)².

The lower bound concerns a witness. The upper bound also holds for the
least such prime and for its maximum over reduced residues. The file
includes the original bound with constant 200000, two big-O forms and
a Linnik-type corollary for the class 1. The result is a formalization
of a known order of growth. It does not prove the smaller conjectural
upper bound in arXiv 2404.02329.

The exact input `GRHLeastPrimeAP.DirichletLZerosOnLine` quantifies over all
positive moduli, all complex Dirichlet characters and all zeros with
0 < Re(s) < 1. The proof takes this as an explicit parameter. No theorem
proving GRH is imported. All ten axiom checks in the final module report
only propext, Classical.choice and Quot.sound.

For the complete chain, run `lake build GRHLeastPrimeAP.LeastPrimeAP`.
The development check compiled the D05 proof modules with Lean v4.35.0,
using existing dependency artifacts and compiling the missing formula
module locally. It did not perform an independent full kernel replay.

## Prime extraction from primitive Dirichlet character sums

The main theorem in [PrimitiveTransfer.lean](GRHLeastPrimeAP/PrimitiveTransfer.lean) is a reduction for the least prime in a reduced residue class. It is conditional on a uniform estimate for a family of smooth sums. The file does not derive the estimate from GRH.

For every positive integer m let wₘ be a real weight bounded in absolute value by 1 on the integers 0 < n < 16m, with wₘ(n) = 0 for n ≤ m. Suppose that for every primitive character χ of positive conductor d, including the principal character of conductor one,

    |Σ_{0<n<16m} χ(n)Λ(n)wₘ(n) − 7m·1_{χ=1}| ≤ (24 log d + 144) √m + 27.

Then for every q ≥ 2 and every a coprime to q there is a prime p congruent to a modulo q with

    φ(q) + 1 < p < 57648 (φ(q) log q)².

The proof restricts the sums to primes before applying character orthogonality. If a prime p divides q, then p − 1 divides φ(q). It follows that every prime retained by the cutoff m ≥ φ(q)+1 is coprime to q. The inducing character agrees with the original character there. The price for the deleted nonprime terms is bounded by ψ(16m) − θ(16m), even for the principal character. Mathlib's Chebyshev bound handles this difference. Thus the reduction does not need separate estimates for imprimitive Euler factors.

Writing L = φ(q) log q, take m = ⌈3600 L²⌉. The proof uses log q > 2/3 and 16m ≤ 57648 L² ≤ q²⁰. Each error including the prime-power contribution is strictly below 420 √m log q. Multiplication by φ(q) gives at most the main term 7m because √m ≥ 60 L.

This is a step toward formalizing a classical bound. For the analytic context see [Carneiro, Milinovich, Quesada-Herrera and Ramos](https://arxiv.org/abs/2404.08380). The smaller conjectural bound from [arXiv 2404.02329](https://arxiv.org/abs/2404.02329) remains separate.

### Verification of the transfer theorem

Use Lean v4.35.0 and Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679. Inside a matching Mathlib environment run

```sh
lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false GRHLeastPrimeAP/PrimitiveTransfer.lean
```

The source includes axiom checks for all seven results. PrimitiveTransfer.lean uses Mathlib and no other project imports.

Liuning Peng, with OpenAI Codex assistance. Released under Apache 2.0.

## Completed L-functions

[DirichletHadamard.lean](GRHLeastPrimeAP/DirichletHadamard.lean) gives a separate analytic step, without GRH. For each primitive nonprincipal Dirichlet character χ it proves that the completed L-function has order at most one, locates its zeros in the open critical strip and proves summability of the multiplicity-weighted inverse powers of their norms for all real exponents greater than one. For Λχ(s) ≠ 0 the logarithmic derivative identity is

    Λχ′(s)/Λχ(s) − Λχ′(0)/Λχ(0) = Σρ mρ (1/(s−ρ) + 1/ρ).

The Mellin integral gives a uniform bound on a vertical strip. A Gamma-factor estimate handles the right half-plane, and the functional equation handles the left. The difference of logarithmic derivatives eliminates the derivative of the linear polynomial in the Hadamard factorization.

Run `lake build GRHLeastPrimeAP.DirichletHadamard` and `lake env lean GRHLeastPrimeAP/CheckHadamard.lean` for the analytic file and its axiom checks. The development check used existing compiled dependencies and Lean's command line. It did not rebuild the entire dependency tree.

The analytic argument builds on the Hadamard factorization and zeta-function work of [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/a4fb6989b07e9c76b511807ae93e33e25b820e9b) via [Andrew V. Sutherland's project](https://github.com/AndrewVSutherland/schoenfeld-rh-lean/tree/0e52d7b1a83fb548f6395546828a923a2e3d9627). Both are Apache-2.0. The D05 draft was developed with AI assistance and revised and checked with OpenAI Codex.

## Specialization to the three-scale weight

[TentReduction.lean](GRHLeastPrimeAP/TentReduction.lean) proves the exact shape
of the weight defined in [Defs.lean](GRHLeastPrimeAP/Defs.lean). For m ≥ 1 put
r = √(n/m). The weight is max(0, min(r−1, 2−r/2)), so it vanishes for
n ≤ m and n ≥ 16m, lies in [0,1], and equals 1 at 4m. The theorem
`exists_prime_modEq_of_tent_estimate` uses the primitive estimate stated
above for this particular weight. The connecting implication is
`DirichletLZerosOnLine → PrimitiveTentEstimate`, proved in the final module. No proof of RH or GRH is imported here.

Run `lake build GRHLeastPrimeAP.TentReduction` for this step. The development
check reused the compiled definitions and compiled the weight proof against
the new primitive transfer theorem. The three axiom reports in the file
contain only propext, Classical.choice and Quot.sound.

## The three-scale Perron kernel

[TentWeight.lean](GRHLeastPrimeAP/TentWeight.lean) expresses the weighted sum
as a combination of three Riesz sums with coefficients 2, −3, 1 and
cutoffs 16m, 4m, m. Constant terms and inverse square roots cancel exactly.
The resulting kernel is

    Eₘ(s) = (2(16m)^s − 3(4m)^s + m^s) / (2s(s+1/2)).

For m ≥ 1 it has value 7m at s = 1. On the critical line
|Eₘ(s)| ≤ 8√m/|s|². For real r ≥ 1 it satisfies |Eₘ(−r)| ≤ 12/r².
These estimates are unconditional. Applying them at the nontrivial zeros
requires control of the zeros. Run `lake build GRHLeastPrimeAP.TentWeight`
for this step. The source includes six axiom checks.

## From the strip version of GRH to Mathlib RH

[RHBridge.lean](GRHLeastPrimeAP/RHBridge.lean) treats the zeta value at zero
separately. Reflection and nonvanishing on the closed right half-plane
force every remaining zero outside the open strip to be a negative even
integer. Applying the strip hypothesis just to modulus one then yields
Mathlib's `RiemannHypothesis`. This implication retains the hypothesis
`DirichletLZerosOnLine` and imports no proof of it.

## The inverse-square sum over zeros

[DirichletZeroSum.lean](GRHLeastPrimeAP/DirichletZeroSum.lean) proves,
under the Dirichlet strip hypothesis and for primitive nonprincipal χ
of modulus N, that the sum of mρ/|ρ|² over completed L-function zeros is
at most 3 log N + 18. Here mρ is the analytic order of vanishing.

Subtract the logarithmic derivative identities at 2 and −1. The functional
equation expresses the resulting real part in terms of log N and two
logarithmic derivatives at 2, one for χ and one for its inverse. Each real
part is at most 3. Under GRH, each difference term contributes
3mρ/(9/4 + Im(ρ)²), at least mρ/(3|ρ|²). The result also includes
summability, so the bound cannot hold by the default value of a divergent
sum in Lean.

## The principal estimate

[Principal.lean](GRHLeastPrimeAP/Principal.lean) proves, under Mathlib RH,

    |Σ_{0<n<16m} Λ(n) wₘ(n) − 7m| ≤ √m + 25    (m ≥ 1).

The proof applies Sutherland’s smoothed zeta formula at the three cutoffs.
His inverse-square sum bound 1/20 for the zeros on RH controls the nontrivial
zeros. The bound for the trivial zeros uses the inverse-square kernel
estimate. This supplies the scalar estimate needed at conductor one.

## The pole term for even characters

[PerronSquare.lean](GRHLeastPrimeAP/PerronSquare.lean) proves the vertical
line integral for yˢ/s² with c = Re(s) > 0 and y ≥ 1, with value log y
after normalization. For a positive shift a the difference of two simple
poles divided by a is 1/(s(s+a)). The integral follows by dominated
convergence as a tends to zero, using the Perron difference formula and
integrable bounds from SchoenfeldRH. A second lemma proves integrability
for every y > 0.

## Nonprincipal primitive characters

[DirichletExplicit.lean](GRHLeastPrimeAP/DirichletExplicit.lean) derives the
smoothed explicit formula for a primitive nonprincipal character by
integrating the logarithmic derivative expansion against the Riesz kernel.
The proof adapts the integration and summation argument of Sutherland's
[SchoenfeldRH.Explicit.Formula](https://github.com/AndrewVSutherland/schoenfeld-rh-lean/blob/0e52d7b1a83fb548f6395546828a923a2e3d9627/SchoenfeldRH/Explicit/Formula.lean)
to the two gamma factors.

For even characters the pole term contributes −log N at a single cutoff.
It becomes −2 log 2 after taking the three-scale combination. Odd characters
have a different sequence of trivial zeros and a constant that cancels.
Under GRH the nontrivial zero contribution is at most
8√m (3 log q + 18). Including the other terms gives an upper bound
(24 log q + 144)√m + 27 for the absolute value of the weighted sum.
