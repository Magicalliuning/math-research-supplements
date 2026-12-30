# The exact part of the R2 energy measured by 30 controlled phases

Liuning Peng (@Magicalliuning), with OpenAI Codex, 30 December 2026.

[TwistEnergy.lean](TwistEnergy.lean) uses the coordinates of [the four-term lower bound](ThirtyBipartitionsProof.md) and the centered [row identity](RowFormula.lean) from the R2 expansion of @TheBeems and @longvvy. The goal is the [two-ququint stabilizer purity conjecture](https://arxiv.org/abs/2607.07197), which remains open.

Let $C(u)$ denote the population autocorrelation and $r_{uv}$ the squared Weyl overlap. For each line and twist define
$$d_{is}=\gamma_{is}-(\mu_i+\nu_i-c),\qquad
x_{istk}=r_{te_i,\,kf_i+stg_i}-C(te_i),$$
where $s,k$ range over $\mathbb Z/5$ and $t$ is nonzero. Then, even without normalization, the off-axis rectangle energy satisfies the exact decomposition

$$ E=\underbrace{\frac1{20}\sum_{i,s}d_{is}^2}_{T}
+\underbrace{\frac1{25}\sum_{i,s,t,k}(x_{istk}-d_{is}/4)^2}_{R} . $$

Indeed the 600 labels with nonzero shift occur once, and row Parseval gives $\sum x^2=25E$. Within each block, $\sum_{t,k}x_{istk}-5d_{is}$ is independent of $s$. The cross term cancels upon using $\sum_s d_{is}=0$. This proves $T\le E$ directly.

For a normalized state the exact remaining criterion is $D-V-T\le R$ using the [original R2 quantities](Global.md). Thus whenever $V+T\ge D$, no lower estimate of the remainder is needed. The open range has $V+T<D$.

For replay under Lean 4.33.1 with matching Mathlib, append `TwistEnergy` to the [30-term replay command](ThirtyBipartitionsProof.md).
