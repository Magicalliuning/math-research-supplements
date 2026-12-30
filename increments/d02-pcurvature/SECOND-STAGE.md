# D02 second stage

Liuning Peng · 30 December 2026 · Lean 4.34.1 · developed with OpenAI Codex

## Scope of the scalar and system results

[Family](compatibility/Family.lean) uses a single proof of
`PCurvatureTheory.Grothendieck` to supply the six system and eight scalar
branches of the archived task. [ScalarTransfer](PCurvatureLinearODE/ScalarTransfer.lean)
passes through the companion matrix and handles both versions of the modular
basis assumption. [Irreducible](compatibility/Irreducible.lean) imports
the original reduction to tame irreducible systems over the complex numbers.
A proof of that last case is still an argument of the theorem.
The stage covered here does not include a build of `PCurvature.Main`.

[ChallengeAudit](PCurvatureLinearODE/ChallengeAudit.lean) verifies the original
seventeen statements with their original premises. The [signature comparison](audit_targets.py)
checks those statements against the archived file, the fourteen projected
statements with their criterion removed, and the independently proved cases.
The two ambiguous derivative iterates inside the definition of `ScalarForm` are
written as polynomial derivatives. The archived declaration order is used below.

| Numbers | Scope | Remaining premise at this checkpoint |
| --- | --- | --- |
| 1–3 | Vanishing curvature and two modular basis constructions | None beyond the explicit data of each problem |
| 4–5 | Full-rank system and full-Wronskian scalar versions | System criterion |
| 6–9 | [First-order homogeneous equations](PCurvatureLinearODE/FirstOrderAudit.lean) | Independent proofs for all four |
| 10 | Rational scalar equation with modular bases | Scalar criterion |
| 11 | [All orders of the Euler equation](PCurvatureLinearODE/EulerAudit.lean) | Independent proof |
| 12–13 | Gauss modular bases and interlacing | Scalar criterion |
| 14 | Dihedral family | [Independent proof](PCurvatureLinearODE/DihedralAudit.lean) |
| 15–17 | Tetrahedral, octahedral and icosahedral parameters | Scalar criterion |

The [Euler proof](PCurvatureLinearODE/EulerProof.lean) removes one factor at a
time. Its correction term is an eigenfunction divided by a product of nonzero
differences of exponents. The [logarithmic derivative](PCurvatureLinearODE/AnyFieldRatio.lean)
argument works at a singular center as well.

For the [dihedral proof](PCurvatureLinearODE/QuadraticAlgebraic.lean), put
t = 2x − 1 and Δ = t² − 1. The auxiliary pair satisfies u′ = rv,
Δv′ = ru − 2tv and has constant norm u² − Δv². Multiplying two such
pairs adds their frequencies. After taking a positive power to clear
the denominator of r, a unit pair of the opposite frequency makes the
first component constant. A quadratic identity recovers the powered
component as an algebraic series. [Polynomial descent](PCurvatureLinearODE/QuadraticDescent.lean)
then recovers u, including when the norm vanishes. No division by Δ occurs.

## Single solutions and the original linear variant

The [source problem](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/LittProblems/1.lean)
allows nonlinear equations. We impose homogeneity and linearity in the dependent
variables. The two implications below have different targets. The first produces
one localization of the integers containing all coefficients. The second
produces algebraicity over the polynomial ring.

* [OrdinaryEquivalence](PCurvatureLinearODE/OrdinaryEquivalence.lean) proves
  the equivalence of the linear rational formulation and a polynomial linear
  equation whose leading coefficient is nonzero at the origin. For the forward
  implication, differentiate the identity between the regular and linear
  presentations with respect to the dependent variables and specialize at the
  initial jet. The square of the specialized regular denominator is common
  to all coefficients. [RegularOperator](PCurvatureLinearODE/RegularOperator.lean)
  gives the same operator for every solution of the original right-hand side.
* [ConstantRelations](compatibility/ConstantRelations.lean) proves that a single
  omega-integral solution of order n is algebraic if there are n−1 other
  algebraic solutions independent over the rational constants. This uses
  the determinant and the abelian integral theorem. If the last column is
  dependent, ordinary-point uniqueness recovers the constant relation. At order
  two a single nonzero algebraic solution suffices, even if it vanishes at zero.
  [AllCenters](compatibility/AllCenters.lean) needs the full determinant condition
  to transfer the conclusion to all characteristic-zero fields and centers.
* [Residual](compatibility/Residual.lean) proves two equivalences. It suffices to
  consider nonzero solutions of order at least two without the auxiliary family
  above. For the second implication the order-zero coefficient of the operator
  may also be assumed nonzero as a polynomial. Its vanishing permits factoring
  off the derivative on the right and using [Primitive](compatibility/Primitive.lean).
  Neither residual problem has been solved here.
* Additional single-solution cases include [affine equations with constant
  coefficients](PCurvatureLinearODE/Affine.lean) and equations involving only
  the [two highest derivatives](compatibility/TopTwo.lean). The latter admit
  [a version at singular centers](compatibility/Iterated.lean) with coefficients
  in one localization.

## Provenance and submission

See [NOTICE](NOTICE) for Cameron-Lyons' original rank-one argument, the Formal
Conjectures predicates, and the contributions of constantterm/gln. The arithmetic
integration step alone was submitted as [OMA batch 411196](https://github.com/lefttosolve2/open-math-agents/pull/411196).
It targets H2 of [reduction 371921](https://github.com/lefttosolve2/open-math-agents/pull/371921).
The Lean 4.33.1 local check of the submission body used an extracted declaration.
The provenance guard rejected that harness. The submitted source imports the
merged parent. This record makes no claim of platform acceptance or priority.

## Reproducibility

[The source manifest](stage2.sha256) lists the 70 local modules and 56
transitive modules of [constantterm/gln at 9924a353](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451)
in import order. The author check used private outputs, including a subset of
upstream objects reused after source and trace checks. All local files passed
Lean elaboration. The [axiom report](stage2-axioms.txt) records every requested
declaration, including some checks of imported declarations. The report count
is not a count of new theorems. There were nonfatal warnings, including
unused parameters and the resolution of the Euler audit's namespace to
`D02Audit.PCurvatureLinearODE`. The [initial replay](VERIFICATION.md) was a
separate run in an empty directory on an earlier, smaller set.

For a fresh replay, set GLN to the pinned source tree with Mathlib and its
packages already built. Run this in the D02 folder with Bash and Lean 4.34.1.
Use a fresh output path outside the source trees. The existing gln build
directory is absent from the search path.

```bash
set -euo pipefail
GLN="$(cd "$GLN" && pwd)"
tmp="$(mktemp -d)"
export LEAN_NUM_THREADS=1 LEAN_PATH="$tmp/out"
for p in "$GLN"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$p"
done
lean --version
while read -r digest file; do
  case "$file" in
    PCurvature/*|GaussianModel/*)
      root="$GLN"
      option=-Dlinter.all=false ;;
    *)
      root="$PWD"
      option=-DrelaxedAutoImplicit=false ;;
  esac
  printf '%s  %s\n' "$digest" "$root/$file" | sha256sum -c -
  mkdir -p "$tmp/out/$(dirname "$file")"
  lean -j1 -M9000 -DautoImplicit=false "$option" -R "$root" \
    -o "$tmp/out/${file%.lean}.olean" "$root/$file"
done < stage2.sha256
```

To run the text comparison independently, pass an unmodified archived
`Challenge.lean` to `python3 audit_targets.py /path/to/Challenge.lean`.
Its SHA-256 must equal the value in [the comparison log](targets-compare.txt).
