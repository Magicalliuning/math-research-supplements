# An exact compensation condition using only unmeasured pairs

Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6), 29 December 2026.

For two phases $p,q$ with the same magnitudes $m$ and the same complex edge products on a set of shifts $M$, take $N=U\setminus M$. With the notation of [the phase dispersion identity](PhaseRecovery.md), [Transfer.lean](Transfer.lean) proves on any finite abelian group

$$E_U(mp)-E_U(mq)=E_N(mp)-E_N(mq)=\tfrac12(\operatorname{loss}_N(m,q)-\operatorname{loss}_N(m,p)).$$

Every rectangle with at least one measured side is fixed. For two ququints let $U$ be all nonzero shifts. If a full direction is measured, only $20^2=400$ terms remain. If both axes are measured, there are $16^2=256$.

[PhaseThreshold.lean](PhaseThreshold.lean) specializes the identity to the [original R2.H2 quantities](https://github.com/lefttosolve2/open-math-agents/pull/388015). For normalized input, the exact remaining condition is

$$D\le V+E_U(mq)\quad\Longleftrightarrow\quad
\operatorname{loss}_N(m,q)-\operatorname{loss}_N(m,p)\le2(P(mp)-49/625).$$

The baseline $p$ can be any compatible phase assignment. Taking no measured shifts and the positive baseline gives a global equivalence. Theorem `QuquintThreshold.global_iff` restricts the magnitude arrays to [the small joint window](Window.md). It remains open whether their phase dispersion always stays within this bound. No assumption of full support is needed.

This is a quantitative condition for a given completion. The [finite mask theorem](MaskTest.md) instead determines when the energy is independent of every permitted completion.

```sh
bash replay.sh Energy Shear Bridge ParentData Global Deficit Rows Frame Minimum Variation Extremal Alignment PhaseArc PhaseBudget PhaseRecovery Transfer PhaseThreshold ThresholdCheck
```
