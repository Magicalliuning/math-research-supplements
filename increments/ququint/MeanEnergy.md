# A measured-data interval for every compatible completion

Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6), 29 December 2026.

[MeanEnergy.lean](MeanEnergy.lean) allows arbitrary measured **complex** products. It applies to every finite abelian group and every choice of energy shifts $U$, measured shifts $M$ and nonnegative magnitudes $m$.

Use [the binary count test](MaskTest.md) on each ordered pair of parallel rectangles. Write $A$ for the total weight $a_xa_y$ of the unbalanced pairs as defined in [Ambiguity.md](Ambiguity.md). Given one compatible phase field $p$, put

$$C_* = \sum_{u,w\in U}\sum_{x,y\ \mathrm{balanced}}
a_xa_y\operatorname{Re}(R_p(x)\overline{R_p(y)}).$$

Both $A$ and $C_*$ are invariant under every change of phase preserving the measured edge products. For every compatible phase field $q$,

$$C_*-A\le E_U(mq)\le C_*+A.$$

Moreover, $C_*$ is exactly the average energy after multiplying $p$ by all compatible fifth-root rotations, including the identity. Hence a threshold $k$ is guaranteed for **all** compatible completions if $k\le C_*-A$, and can hold for all of them only if $k\le C_*$. A threshold in the intervening interval needs further analysis. For the original compensation problem take $k=D-V$ and $U$ all nonzero shifts.

The proof expands each squared correlation into real cross products. Every balanced term is unchanged pointwise. Every unbalanced term averages to zero by character orthogonality. This extends the [positive-baseline calculation](Ambiguity.md) without changing the hypotheses on the support or the ambient group.

```sh
bash replay.sh PhaseBudget PhaseRecovery MaskTest Randomize Ambiguity MeanEnergy MeanAudit
```
