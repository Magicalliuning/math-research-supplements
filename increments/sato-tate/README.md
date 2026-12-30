# Prime counting for the elliptic Sato–Tate theorem

This is a partial Lean formalization by Liuning Peng (Magicalliuning) with AI assistance.
The target is the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/SatoTateConjecture.lean#L169).
The classical theorem is due to the work culminating in [Barnet-Lamb, Geraghty, Harris and Taylor, Corollary 8.9](https://virtualmath1.stanford.edu/~rltaylor/cy2fin.pdf).
This directory does not prove the full conjecture.

[The reduction to three explicit inputs](F387/Periods.lean) proves the interval conclusion from the two F387 law goals and [the rational period-lattice classification](SatoTateElliptic/PeriodInput.lean). It proves the implication from a noninteger geometric endomorphism to a multiplier of the normalized lattice. The [separate D01 application](Port436/Classification.lean) establishes the classification on Lean 4.36.0. The reduction is on Lean 4.34.1. These have not been linked in one Lean environment. The large upstream proofs of both universal F387 law goals are also outside the verified subset.

[The trace identity](F387/Inflation.lean) is proved for the original equation outside finitely many primes. The rank is computed from the period basis. The [Haar half-trace law](SatoTateElliptic/HaarTrace.lean) follows from left invariance.

Earlier intermediate criteria below retain hypotheses discharged later in the sequence.

## Counting transfer

* `SatoTateElliptic/Portmanteau.lean` bounds a closed interval by continuous tents and restores the omitted primes in both the numerator and denominator. The proof includes singleton intervals.
* `SatoTateElliptic/PlaceTransfer.lean` takes a complex continuous-test law on places indexed by residue norm, with the cutoff and finite-set sums of [OpenAI family 387](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSDSpec/Trace/RegularLaw.lean#L46-L54). It proves the reindexing at the real cutoff N − 1 for every natural N. The limit holds for any continuous real statistic that agrees with the samples outside a finite set, without a bound at the exceptional primes.
* `elliptic_of_class_law` specializes this to the precise affine point count, half-trace normalization and closed-form CDF of the target. The relevant definitions in `Defs.lean` are extracted from Formal Conjectures. The proof takes the class law, the trace comparison and the pushforward interval mass as hypotheses. It does not establish these for all curves outside the thirteen CM values.

## Arithmetic restrictions on CM orders

`QuadFormReduction.lean` treats small discriminants and reduces primitive forms for the thirteen listed absolute discriminants. `Conductor.lean` uses only inequalities on the separate prime-power indices and one additional unit condition modulo six. At absolute field discriminant 3, the conductor 6 passes every prime-power test. The pair (1, 2) has norm 7 in Eisenstein coordinates and its second coordinate is neither zero nor a unit modulo six. This excludes the mixed case when the covering property holds.

The conductor theorem assumes the field list, the local bounds and the stated covering property. Proving these inputs from complex multiplication, and evaluating the singular moduli, are separate tasks.

## Elliptic fixed points

`EllipticPoints.lean` proves modular invariance for the classical function E₄³/Δ and computes its values at the order-three and order-two elliptic points. The proof uses the stabilizers and the weight-four and weight-six transformation laws. It does not compute the other eleven rational CM values.

## Rank-two linear algebra

`SatoTateElliptic/LinearAlgebraBridge.lean` proves four independent facts used in comparing the arithmetic and compact groups.

* A subgroup defined by determinant one and unitarity is maximal compact inside the determinant-one group. The argument diagonalizes the Hermitian square and bounds powers inside a compact set.
* A rationally defined subgroup containing the matrices congruent to the identity in a full integral matrix lattice is the whole complex general linear group in dimension two. The statement gives the required rational polynomial criterion explicitly.
* The two-dimensional generalized-eigenspace condition used for Jordan semisimplification preserves trace. In the repeated-root case the square of the shifted matrix vanishes.
* In a characteristic-zero quadratic algebra with nonzero discriminant, a square-zero difference from one vanishes.

These results do not by themselves prove the arithmetic image condition or the distribution of traces.

## Rotations and moments

For a probability distribution on a three-sphere invariant under rotations mixing the first coordinate with each other coordinate, `Rotation.lean` differentiates an invariant mixed moment. The sum of the three derivative identities gives the recurrence (n + 4) M(n + 2) = (n + 1) M(n) and the first moment vanishes. The recurrence and mass determine the moment sequence.

## Semicircle law

`Semicircle.lean` defines the probability measure using the semicircle density. It proves the exact closed interval mass for every pair of ordered real endpoints, including singleton intervals and intervals outside the support. It derives the moment recurrence by integrating the derivative of a monomial times the three-halves power of one minus the square.

## Determination by moments

`MomentLaw.lean` uses polynomial approximation on the unit interval from −1 to 1 and the uniqueness of finite measures tested on bounded continuous functions. Thus the moment calculation identifies the complete pushforward law.

## Haar half trace

`HaarTrace.lean` proves the pushforward identity directly for any compact subgroup of the complex general linear group given by determinant one and unitarity. It uses left translations by three explicit families of matrices to rotate the first column, then identifies the half trace with its first real coordinate.

## Good integral models

`SatoTateElliptic/GoodModel.lean` compares the affine count in the target with the number of points over the residue field including the point at infinity. It constructs a p-adic integral lift of the supplied rational equation with unit discriminant outside a finite set. The equation is not assumed to be minimal. No trace of a Galois representation is computed in this module.

## From almost all principal primes to all ideals

`SatoTateElliptic/CofinitePrincipal.lean` proves a criterion for a Dedekind domain to be a principal ideal ring. If generators are given for all but finitely many height-one primes, take any exceptional prime P. The Chinese remainder theorem produces an element in P but outside P² that is one modulo every other exception. Its ideal is P times a product of principal primes. Cancellation shows P is principal too. This removes the finite exceptions without invoking a separate density or class field theorem.

## Recognizing the period invariants

`SatoTateElliptic/PeriodIdentity.lean` characterizes the invariants of a lattice from an even meromorphic coordinate with the prescribed double pole and cubic differential equation. Subtract the Weierstrass function, remove the singularity using two divided differences, then apply compactness modulo the lattice and Liouville's theorem. The cubic equation forces the constant difference to vanish, and identifies both invariants.

## Reproduction

Use Lean 4.34.1 and the Mathlib revision in `lakefile.toml`. Run the following in this directory.

```sh
lake update
lake exe cache get
lake build
lake env lean AuditTransfer.lean
lake env lean AuditPeriod.lean
lake env lean AuditPrincipal.lean
lake env lean AuditModel.lean
lake env lean AuditHaar.lean
lake env lean AuditMoment.lean
lake env lean AuditSemicircle.lean
lake env lean AuditRotation.lean
lake env lean AuditLinear.lean
lake env lean AuditJ.lean
lake env lean AuditConductor.lean
```

The local check used direct single-threaded Lean invocations with pinned Mathlib artifacts. The audit lists the theorem dependencies on axioms. The checked declarations use only `propext`, `Classical.choice`, and `Quot.sound`. The Mathlib-only build does not import the F387 proof.

See `NOTICE` for source credits and `LICENSE` for the Apache 2.0 license.

## Link to the F387 specification

`F387/RationalFrame.lean` imports OpenAI's actual `Frame` and `Distributed` declarations. The frame can be arbitrary. The proof transports its index across the standard rational frame and uses the norm identity to prove injectivity and identify the range with the primes. Consequently `Distributed.initial` supplies the required continuous-test law. In this result, `Distributed`, the trace comparison and the trace distribution remain hypotheses. The file is separate from the default Mathlib build.

For this optional check, use a checkout of [openai/math](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean) at that commit. Build the two imports with its Lake configuration. After building the Mathlib-only project above, set `ST` to this directory and run from the upstream `lean` directory.

```sh
lake build OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.RegularLaw OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
export LEAN_PATH="$(lake env printenv LEAN_PATH):$ST/.lake/build/lib/lean"
mkdir -p "$ST/.lake/build/lib/lean/F387"
lean -j1 -R "$ST" -o "$ST/.lake/build/lib/lean/F387/RationalFrame.olean" "$ST/F387/RationalFrame.lean"
lean -j1 -R "$ST" "$ST/AuditFrame.lean"
```

The local verification used the pinned Lean binary, existing dependency artifacts, and direct compilation of the missing interface modules. It did not replay the large proof modules implementing the two upstream goals.

## Application to an F387 marking

`F387/RankTwo.lean` works with the original `Sato.ClassAt`, `Envelope` and `HasLaw` declarations. It identifies the multiplier from the alternating form, descends real half trace to conjugacy classes and removes the auxiliary residue characteristic. It uses `Law.Goal canonical` as a hypothesis.

To check this module, also build `OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Sato` and `OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Law.Law` in the pinned upstream checkout. In the environment used for `RationalFrame`, compile `RankTwo` and check `AuditRank.lean`. This module uses the upstream specifications. No axiom for either goal has been added.

## Maximal order and quadratic radicand

`F387/PlateDiscriminant.lean` uses F387's oriented integral basis from `BSD.P6.Prim.Plate`. For D = −(gB² + 4gA) = k² m with m squarefree, integrality of (2gQa − gB)/k forces k to divide 2. If k = 2 and m ≡ 3 (mod 4), the integral half-translate would instead force 4 to divide 2. This proves the exact discriminant conversion. The field-list corollary requires a principal ideal ring and the forward implication of [the tenth-discriminant authors' CN1 classification](https://github.com/DrMurphyIsIn/boundaries-of-class/blob/9078b2bbf205e494b659035465b73e3451738463/determinant/formalization/ELEM/Main.lean) as explicit premises. No proof code from that project is included.

With the same F387 setup, build `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Plate`, compile `F387/PlateDiscriminant.lean` and run `AuditPlate.lean`.

## A single integral realization

`F387/Marked.lean` takes `Sato.Goal canonical` and `Law.Goal canonical` as explicit inputs. For one marking it needs rank two, a single full integral realization, the arithmetic Frobenius trace identity away from finitely many places, and the compact-group half-trace law. Rank elimination happens before forming the group, so no comparison of Haar measures across index casts is required.

Compile `F387/Marked.lean` after `RankTwo` with the same pinned environment, then run `AuditMarked.lean`.

## Arithmetic criterion

`F387/Reduction.lean` assembles the group and measure calculations with the F387 marking. In `of_arithmetic` the remaining upstream inputs are `Sato.Goal canonical` and `Law.Goal canonical`. For a given rational elliptic curve one must still provide abelian-variety data and a marking of rank two such that one integral realization has full image and its arithmetic Frobenius trace agrees with the affine point-count trace away from a finite set. In particular there is no proof here that excluding the thirteen listed j-invariants supplies all these inputs.

Compile `F387/Reduction.lean` after `Marked` with the optional F387 environment and the Mathlib modules built, then run `AuditReduction.lean`.

## Specialization to the given curve

`F387/Curve.lean` uses the original Weierstrass equation via `Cubic.ec`. The comparison of Lie bases and the real dimension of the period basis prove the rank of any F387 marking is twice the dimension of its abelian variety. In particular the rank for this curve is two. The Sato–Tate specification supplies a marking. The local arithmetic hypotheses in `of_image_and_trace` require full integral image at some prime for each non-CM marked curve, and agreement of the arithmetic Frobenius trace with the affine point count at all but finitely many places for each auxiliary prime.

For the optional check, build `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Basic` and `OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Lie` as well, then compile `F387/Curve.lean` after `Reduction` and run `AuditCurve.lean`.

## Thirteen integral singular values

`F387/CMTable.lean` combines the two elliptic fixed points with the eleven signed Fourier-parameter bounds from D01. The conclusion for a primitive form uses an already listed absolute order discriminant and an integer value of the modular function. These hypotheses are important. The table does not classify all rational values on the upper half-plane.

Use the [numerical compatibility patch](Port434/README.md) to reproduce the D01 dependencies. This file only needs the Mathlib project and the D01 modules on the search path. Compile `F387/CMTable.lean` and check `AuditTable.lean` in that environment.

## A pointwise trace input

`F387/LocalTrace.lean` takes the trace formula only at a good integral model and an auxiliary prime distinct from the residue characteristic. It supplies the finite-exception argument and the passage to the point count on the original equation. It does not prove the good reduction trace formula itself. Compile after `F387/Curve.lean` and the Mathlib project, then run `AuditLocal.lean`.

## Arithmetic without a marking

`F387/Intrinsic.lean` identifies the compatible sequences in the F387 marking with the integral Tate module in the group scheme library. The comparison is linear and intertwines the two Galois actions. It preserves traces and transfers surjectivity onto integral automorphisms to the full matrix image in any marking. Thus `of_tate_image_and_trace` needs only intrinsic arithmetic statements on that Tate module in addition to the two upstream goals. It does not prove either arithmetic input.

Compile after `F387/LocalTrace.lean`, including `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.GS` among the upstream dependencies. Then run `AuditIntrinsic.lean`.

## Coefficient systems

`F387/Coefficient.lean` uses the comparison in `BSD.Common.RealizationTate` for a semiabelian group scheme. The full-image hypothesis now has the matrix shape of F387's coefficient representation. The trace hypothesis is evaluated on arithmetic Frobenius in those coordinates. The comparison does not prove that an elliptic curve outside the thirteen values has full image.

Build the above upstream module, compile `F387/Coefficient.lean` after `Intrinsic` and run `AuditCoeff.lean`.

## Count polynomial

`F387/PointFactor.lean` verifies that a model with unit discriminant is minimal over the local discrete valuation ring. Translating the residue fields using Mathlib's p-adic equivalence gives F387's `FromReduction` predicate for the polynomial with constant term 1, linear coefficient −aₚ and quadratic coefficient p, for all but finitely many primes. This supplies a point-count input for a comparison with Frobenius. It does not by itself compute a Galois trace.

Build the upstream `BSD.Comparator.Elliptic.Factors` module, compile `F387/PointFactor.lean` against the Mathlib library and run `AuditFactor.lean`.

## Removing the trace hypothesis

`F387/Inflation.lean` uses the actual F387 Euler comparison. The geometric Frobenius polynomial is reversed and the variable scaled by the norm. Its linear coefficient is minus the norm times the geometric trace. The adjugate identity for a similitude of a nondegenerate alternating form turns this into minus the arithmetic trace on the integral Tate module. The comparison with the supplied equation holds at all but finitely many primes. This removes the independent trace input from the interval criterion.

Compile after `Coefficient` and `PointFactor` with the pinned upstream `BSD.Comparator.Elliptic.Fresh` and its imports built, then run `AuditInflation.lean`. The two universal goals and the full integral image criterion remain hypotheses of `of_full_image`.

## Geometric non-CM hypothesis

`F387/Geometric.lean` applies F387's own integral image results `EC.broad` and `EC.Broad.full`. Under the two F387 law goals, `geometric` gives the interval theorem for an elliptic curve with no noninteger endomorphism over an algebraic closure. The theorem `of_cm_classification` retains the implication from geometric CM to membership of the j-invariant in the list of thirteen. It does not substitute one definition for the other.

Build the upstream `BSD.Common.EC.NonCM` and `BSD.P6.Prim.CM` modules and compile after `Inflation`. The check uses the [author patches published with the independent verification](https://math.mit.edu/~drew/full-bsd/), specifically the local-field conversion patch for a transitive dependency in `BSD/Modular/TameImpl`. Both patch files were checked against [the published checksums](https://math.mit.edu/~drew/full-bsd/patches/SHA256SUMS). Reapply them at the root of the pinned openai/math checkout before building the optional upstream dependencies. Run `AuditGeo.lean` to inspect the axioms.

## The quadratic field attached to a CM curve

`F387/FieldClass.lean` applies `Acquire.fromCM`, `exists_sailing` and `Sailing.span`. The reference curve has good reduction away from finitely many primes, so all but finitely many prime ideals of its quadratic field have explicit generators. The Dedekind-domain argument proves that the whole ring of integers is principal. Consequently `cm_yields_principal_field` supplies an isogeny to a reference curve with class number one for the maximal order, with no class-number assumption. The separate corollary `palette_disc_listed` still takes the forward direction of the field classification. This result does not classify nonmaximal orders of isogenous curves.

Build `BSD.P6.Prim.Acquire.Acquire` and `BSD.P6.Prim.Sail` in the optional upstream setup. Compile after `PlateDiscriminant` and the Mathlib project, then run `AuditField.lean`.

## Comparing the CM statements on Lean 4.36.0

`SatoTateElliptic/PeriodInput.lean` defines the statement `PeriodClassification` and the period condition it uses. The exact same source files for `Defs` and `PeriodInput` were checked on Lean 4.34.1 and 4.36.0. The optional [classification check](Port436/Classification.lean) on Lean 4.36.0 imports the [D01 proof](https://github.com/Magicalliuning/math-research-supplements/blob/7f6faf56100f17a195a3eda2b3343fa04c33049b/increments/serre-periods/wang/SerreUniformity/ClassInput.lean). Both the period condition and the list agree by definitional equality. The application of D01 yields `PeriodClassification` on that toolchain.

To reproduce this part, follow the D01 [CM reproduction instructions](https://github.com/Magicalliuning/math-research-supplements/blob/7f6faf56100f17a195a3eda2b3343fa04c33049b/increments/serre-periods/CM.md) and keep the resulting Lean path with `SerreUniformity.ClassInput`. Use a fresh directory for the two shared files and the check. With the absolute source directory in `ST`, run the following with the 4.36.0 tools.

```sh
mkdir -p SatoTateElliptic
export LEAN_PATH="$PWD:$LEAN_PATH"
for f in Defs PeriodInput; do
  lean -j1 -R "$ST" -o "SatoTateElliptic/$f.olean" "$ST/SatoTateElliptic/$f.lean" || exit 1
done
lean -j1 -R "$ST" "$ST/Port436/Classification.lean"
```

The two toolchains use different Mathlib revisions. This is a statement comparison and a separate proof on 4.36.0. It does not link 4.36.0 compiled files into the F387 environment.

## From geometric endomorphisms to lattice multipliers

`F387/Periods.lean` uses the differential of the original Weierstrass equation to pull back the period lattice. The shifted x-coordinate is even and doubly periodic. Its principal part and differential equation give precisely g₂ = c₄/12 and g₃ = c₆/216 by `PeriodIdentity.recognize`. A noninteger geometric endomorphism gives a noninteger multiplier through F387's `Spark.sounding`. This proves `period_cm_of_geometric`.

Compile after `Geometric`, `PeriodInput` and `PeriodIdentity`, adding the upstream modules `BSD.P6.Prim.Acquire.Spark`, `BSD.P6.Prim.Curve`, `BSD.P6.Star.Arch` and `BSD.Common.GS.LatticeRank`. Run `AuditPeriods.lean`. The two law goals and the exact statement `PeriodClassification` are explicit premises of `of_period_classification`. The classification check on Lean 4.36.0 above does not discharge that premise inside Lean 4.34.1.
