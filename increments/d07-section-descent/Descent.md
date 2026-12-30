# Finite descent tests on the étale fibre functor

Liuning Peng · D07 · Lean 4.34.1 · Apache-2.0

[FiniteDiagrams.lean](SectionDescent/FiniteDiagrams.lean) works with a geometric base point
of a scheme over a field K. For fields Lᵥ, maps rᵥ from their absolute
Galois groups to Gal(K), and prescribed local sections ℓᵥ above these maps,
assume that the union of the conjugates of the images of the rᵥ is dense.
The code calls this hypothesis `Detects`.

## Statements

* `passes_iff_matches` glues separate solutions on finite lists of finite
  étale covers. The chosen actions, and the changes of coordinates at each
  place, must respect maps within each list. Choices on different lists can
  be unrelated. A global section with all the prescribed local behaviours
  exists exactly when every list passes.
* `finiteLifts_iff_matches` gives the same criterion using one finite
  monodromy representation at a time. Here the lifts must respect the
  projection, and local conjugation is geometric.
* `point_of_constantDescent` uses the weaker test for finite **constant**
  groups. Given any locally constant homomorphism q from the arithmetic
  fundamental group to a finite group Q, there must be a locally constant
  homomorphism b from Gal(K) to Q whose local restrictions are conjugate
  in Q to q composed with ℓᵥ. There is no compatibility requirement between
  different q and no projection constraint on b. For a smooth proper
  geometrically connected curve of genus at least two over a number field,
  this implies existence of a rational point **assuming the section
  conjecture**. The reverse direction of `constantDescent_iff_point`
  chooses a family of local sections by restriction.
* `finite_obstruction` gives a failing finite diagram for each prescribed
  family when the curve has no rational point, under the same assumptions.

## Argument

Pullback to a geometric point reduces finiteness of a fibre to finiteness of
algebra maps from a finite algebra to a field. Two candidate actions on a
given finite fibre have the same kernel on a dense set, hence everywhere
by continuity. Each therefore factors through a common finite quotient.
Rado selection first fixes the actions and then, separately for each place,
the local changes of coordinates.

For constant groups, interpolation initially gives only a homomorphism.
Its projection back to Gal(K) preserves conjugacy classes on a dense set.
Each open normal subgroup equals its inverse image, so the induced map
on each finite quotient is injective and therefore surjective. Compactness
gives an automorphism, whose inverse corrects the interpolating map to a
section. This correction only proves **existence**. It does not identify a
given family with the localizations of the resulting point.

## Scope and attribution

The tests are formulated in terms of continuous homomorphisms, the
nonabelian H¹ description for finite constant coefficients. The file does
not construct completions or adelic points, prove Chebotarev density, or
formalize the equivalence with geometric twists of torsors. The legacy
name `HasFiniteEtaleDescent` in the initial bridge denotes one compatible
global action system. The main constant-group test is `ConstantDescent`.

The mathematical background is [Harari and Stix, *Descent obstruction and
fundamental exact sequence*, §§1–2](https://arxiv.org/abs/1005.1302).
See also [*Chabauty–Kim, finite descent, and the Section Conjecture for
locally geometric sections*, Theorem 2.7](https://arxiv.org/abs/2305.09462).
No priority claim is intended.

The definitions through `SectionsAndComplements.SectionConjecture` are
excerpted from [constantterm/gln, Challenge.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L29400-L29504)
under Apache-2.0. Standalone imports replace the challenge harness.
The original D07 bridge was developed with AI assistance and the finite
diagram, finite quotient and interpolation proofs with OpenAI Codex.
The proof of the section conjecture in the external library is not imported.

## Checking

With the pinned Mathlib cache available, run

```sh
lake build SectionDescent.FiniteDescent
lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false SectionDescent/FiniteDiagrams.lean
```

The four inherited signature checks and the named axiom reports are at the
end of the file. Only propext, Classical.choice and Quot.sound are allowed.
