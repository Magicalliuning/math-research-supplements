# Compatible actions on finite étale fibres

Liuning Peng · D07 · Lean 4.34.1 · Apache-2.0 · AI-assisted formalization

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
