# D02 · linear differential equations

Liuning Peng · 30 December 2026 · Lean 4.34.1 · Apache-2.0 · developed with OpenAI Codex

## What was checked

[ChallengeAudit.lean](PCurvatureLinearODE/ChallengeAudit.lean) contains the seventeen
archived challenge statements in a separate namespace. The two ambiguous derivative
iterates in the scalar criterion are explicitly polynomial derivatives. The file
proves agreement of the recursive definitions before applying the results. Its
seventeen axiom reports use only propext, Classical.choice and Quot.sound.

| Scope | Proof |
| --- | --- |
| Unconditional, all sufficiently large primes | [Full-rank integral jets imply vanishing p-curvature](PCurvatureLinearODE/System.lean), [Gauss residue interlacing gives two polynomial solutions with nonzero Wronskian](PCurvatureLinearODE/Interlacing.lean), [distinct Euler exponents give a polynomial basis](PCurvatureLinearODE/EulerBasis.lean) |
| Six reductions assuming the system p-curvature criterion | [Full-rank systems](PCurvatureLinearODE/RationalSystem.lean), [scalar equations with a full Wronskian and order one](PCurvatureLinearODE/Linear.lean), [order-one conversion from a rational right-hand side](PCurvatureLinearODE/RHS.lean) |
| Eight reductions assuming the scalar criterion | [Rational scalar equations](PCurvatureLinearODE/Rational.lean), [Euler](PCurvatureLinearODE/EulerBasis.lean), [two Gauss criteria](PCurvatureLinearODE/GaussScalar.lean) and [four Schwarz instances](PCurvatureLinearODE/Schwarz.lean) |

The last fourteen have an explicit hypothesis even though their axiom reports
contain only standard axioms. [ScalarTransfer.lean](PCurvatureLinearODE/ScalarTransfer.lean)
deduces the scalar criterion from the system criterion. The optional
[compatibility check](compatibility/Upstream.lean) imports the actual upstream
statement and proves that the system predicates agree. It does not load
PCurvature.Main. No independent replay of that full dependency is claimed.

## Further results

- [Finite p-adic precision](PCurvatureLinearODE/JetTransfer.lean) suffices. If q and A have
  degrees at most d, it suffices to control a fundamental matrix through order
  pd + m + p when its determinant starts at m with a p-adic unit. The proof
  does not require the determinant to be a unit at the expansion point.
- [One nonzero column](PCurvatureLinearODE/Omega.lean) gives a zero determinant
  of the curvature numerator for all large primes. The [diagonal counterexample](PCurvatureLinearODE/Obstruction.lean)
  has a constant integral solution but its curvature matrix is nonzero at every
  prime. It refutes only the proposed inference to full flatness.
- [Lowering.lean](PCurvatureLinearODE/Lowering.lean) treats a single solution
  without assuming either p-curvature theorem. Write g = D^m f. If c g equals
  a polynomial supported below K plus a sum of b_j D^j g, with c a nonzero
  rational and deg b_j strictly less than j for 1 ≤ j ≤ r, integrality through
  p + r + m for arbitrarily large primes forces f to equal its first K + m
  terms. The [bounded-denominator corollary](PCurvatureLinearODE/Linear.lean)
  uses the localization predicate from the original question.
- The classical interlacing theorem is discussed by [Bostan, Caruso and Roques](https://arxiv.org/pdf/2304.05061#page=33).
  Our results concern the sufficient direction and the reduction to a polynomial
  basis. No novelty claim is made for the classical mathematics.

## Reproduction

The reference tree for the first replay is [cebd4ce](https://github.com/Magicalliuning/math-research-supplements/tree/cebd4ceef22684be7667388bab3bf5081009b35b/increments/d02-pcurvature).
The [author replay log](replay-cebd4ce.txt) records 27 downstream modules, two
upstream statement modules and the compatibility file. The run completed in
559.62 seconds with 88 distinct axiom reports, including the 17 challenge
statements. The reports count named checks, not mathematical discoveries.
Warnings about deprecated names and redundant tactics remain in the log.
The pinned Mathlib revision is d13f23b723b8a846827a245b89c10fc7d3f11612.
With that dependency prepared, run the following from this directory.

```sh
lake env python3 replay.py
lake env python3 replay.py --gln /path/to/gln
```

The second command includes the first check and additionally compiles two
unmodified, hash-checked statement files from [constantterm/gln](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451)
and the compatibility theorem. The script uses a fresh temporary output
directory and one Lean process at a time. The default Lake target only builds
Blocks. The author run used the same script with an explicit Lean executable
and the existing Mathlib dependency search path.

## Attribution

Definitions of regularity at the initial point, omega integrality and localization,
and the elementary implication from localization to omega integrality are adapted
from [The Formal Conjectures Authors](https://github.com/google-deepmind/formal-conjectures/blob/afa871bc41c37d66121cea679f4e2c3553ac5e7a/FormalConjectures/LittProblems/1.lean),
Copyright 2026 The Formal Conjectures Authors, under Apache-2.0.
The higher derivative identity, companion system and scalar transfer use
[constantterm/gln](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451/PCurvature),
Apache-2.0. The changed imports and namespaces are identified in the source
files. The mathematical conjecture and its scope are due to
[Lam and Litt](https://arxiv.org/abs/2501.13175).

## Left to Solve scope

At [the checked OMA revision](https://github.com/lefttosolve2/open-math-agents/tree/88af2aed79ac0cb6dd3c89fe7a9b63fffe2b500c)
both Lam–Litt root variants already had three reductions. The live
[submission rules](https://lefttosolve.com/join.txt) limit reductions at a node
to three. The [omega variant](https://lefttosolve.com/p/LamLitt.lam_litt.variants.omega_integrality_implies_algebraicity)
asks for a common localization. The [integrality variant](https://lefttosolve.com/p/LamLitt.lam_litt.variants.integrality_implies_algebraicity)
asks for algebraicity. Both allow nonlinear right-hand sides. The rank-one
localization step already has a [proof credited to PythonProgrammer77](https://github.com/lefttosolve2/open-math-agents/blob/88af2aed79ac0cb6dd3c89fe7a9b63fffe2b500c/proofs/LamLitt.lam_litt.variants.omega_integrality_implies_algebraicity.R3.H2.R1.H1.lean).
The [Grothendieck–Katz step R1.H2.R2.H1](https://github.com/lefttosolve2/open-math-agents/blob/88af2aed79ac0cb6dd3c89fe7a9b63fffe2b500c/reductions/wp-grothendieck-katz-p-curvature-conjecture.R1.H2.R2.lean#L667)
requires the full upstream theorem itself. None of the files here proves a
matching open target or supplies a complete reduction of one. No site submission,
PR, point award or platform acceptance is claimed.
