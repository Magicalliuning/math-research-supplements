# Compatible actions on finite étale fibres

Liuning Peng · D07 · Lean 4.34.1 · Apache-2.0 · AI-assisted formalization

## Finite descent with a prescribed family of local sections

[The main theorem](SectionDescent/Cocycles.lean#L169) is
`SectionDescent.finite_descent`. Fix a smooth proper geometrically connected
curve of genus at least two over a number field K, a geometric base point,
and local sections above restriction maps whose conjugate images have dense
union. Assume `SectionsAndComplements.SectionConjecture`.

For each finite group A with continuous Galois action and every continuous
crossed homomorphism from the arithmetic fundamental group to A, require
one global Galois cocycle whose restrictions agree with the prescribed
local pullbacks up to cohomology. Choices for distinct tests are independent.
This condition is equivalent to the existence of a global section that matches
the prescribed family up to geometric conjugacy and arises from a unique
rational point. Uniqueness refers to the point attached to that section.

The [constant group case](Descent.md) supplies an initial section. For each
finite monodromy image, twist its geometric subgroup by this section. Applying
the general test to the difference cocycle gives a geometrically compatible
finite lift. The finite diagram theorem then recovers a matching section.

This is the fundamental group description of nonabelian finite descent.
The Lean development takes local sections and density as inputs. It does not
derive them from completions, prove the section conjecture, or construct the
scheme-theoretic equivalence between torsors and cocycles. See
[Harari and Stix, Propositions 1.2 and 1.5](https://arxiv.org/abs/1005.1302).
The earlier conditional bridge and the new finite descent results have 32
distinct named axiom checks. To check the final six after preparing Mathlib,
run `lake build SectionDescent.FiniteDiagrams` followed by
`lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false SectionDescent/Cocycles.lean`.

## Initial bridge

[FiniteDescent.lean](SectionDescent/FiniteDescent.lean) identifies a single
compatible family of continuous Galois actions on all geometric fibres
with a section of the arithmetic fundamental group. Under the number-field
section conjecture, such a system exists exactly when a smooth proper
geometrically connected curve of genus at least two has a rational point.
It also gives a fixed point in the fibre for a rational lift.

The inherited Lean name `HasFiniteEtaleDescent` refers to this global system.
See [the finite descent tests](Descent.md) for the passage from separate finite
tests to a single compatible family. The
last theorem on local sections constructs restrictions of global sections.
Its negative implication only needs the absence of rational points. It does
not compare adelic points with points on twisted covers.

[Defs.lean](SectionDescent/Defs.lean) uses the declarations from
[constantterm/gln, Challenge.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L29400-L29504)
under Apache-2.0 with a standalone import and formatting. The external
proof of the section conjecture is not imported. See
[Harari and Stix](https://arxiv.org/abs/1005.1302) for mathematical context.

In the original author check, all nine declarations in
[AuditBridge.lean](AuditBridge.lean) used only propext, Classical.choice
and Quot.sound. The release revises explanatory comments and spacing.
With the pinned Mathlib cache available, run

```sh
lake build SectionDescent.FiniteDescent
lake env lean -j1 AuditBridge.lean
```

The separate [local uniformization verification](Uniformization-check.md)
credits the author of that proof.
