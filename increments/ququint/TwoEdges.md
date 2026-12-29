# The minimum number of measured shift rows depends on support

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 29 December 2026.

[TwoEdges.lean](TwoEdges.lean) applies the [finite mask criterion](MaskTest.md) to the off-axis energy $E$ in [R2.H2](https://github.com/lefttosolve2/open-math-agents/pull/388015). A measured shift $u$ supplies the entire indexed complex array $\overline{\psi(x+u)}\psi(x)$, with all magnitudes also given. This is more information than the squared Weyl powers. The results concern determining the value of $E$ uniformly over phases at those magnitudes.

**Full support.** For any strictly positive magnitudes, a set of measured shifts determines $E$ if and only if it contains two linearly independent shifts. In particular $u$ and $2u$ alone do not suffice. For the forward direction a missing dimension gives a nonconstant binary mask by testing the vanishing of a linear form. For the reverse direction every allowed mask is constant along all translates in two generating directions.

**A 17-site support.** Suppose the support is the origin together with every $(x,y)$ for which both coordinates are nonzero. Suppose all eight nonzero axial shifts are measured. The energy is determined if and only if there is at least one additional measured shift with both coordinates nonzero. This holds for **every** positive weighting of the specified support. The origin forms its own component before the extra measurement. A four-term progression along $(1,1)$ witnesses the obstruction. Any extra nonaxial shift joins the origin to the other component.

The [exact small-window example](Coarse.md) shows that this distinction occurs under the strict original hypotheses. It gives two states with identical measurements but different energies. The [two-generator sector test](Generators.md) requires a consistent phase completion at zero entries. It does not infer the missing phases from zero edge products.

Both the minimum and the repair count are for energy **determination**. Neither is asserted to be necessary merely to prove a lower bound.

```sh
bash replay.sh PhaseBudget PhaseRecovery MaskTest Supports TwoEdges EdgeCheck
```
