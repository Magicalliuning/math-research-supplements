# Exactly when measured edges determine the off-axis energy

Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6), 29 December 2026.

[PhaseBudget.lean](PhaseBudget.lean) and [PhaseRecovery.lean](PhaseRecovery.lean) apply to every finite abelian group, with no normalization or support-size assumption. Use $z(x)=m(x)p(x)$ with $m\ge0$, $|p(x)|=1$, arbitrary even at zero sites. Choose any set $M$ of measured shifts and any set $U$ of energy shifts. At each measured shift record all $\overline{z(x+u)}z(x)$. Magnitudes are also known.

Write $R_p(x)=\overline{p(x+w+u)}p(x+w)p(x+u)\overline{p(x)}$ for fixed $u,w$ and $a_x=m(x+w+u)m(x+w)m(x+u)m(x)$. The energy $E_U$ sums the squared moduli of the four-point correlations over $U^2$. The exact identity is

$$2(E_U(m)-E_U(mp))=\sum_{u,w\in U}\sum_{x,y}a_xa_y|R_p(x)-R_p(y)|^2.$$

Call a unit field $b$ free if it has equal values across each measured edge with both ends in the support. Theorem `PhaseBudget.determines_iff` proves the equivalence of two properties for fixed $m,M,U$.

1. For **every pair** of unit phase fields with matching measured edges the energies agree.
2. For every free $b$ and every $u,w\in U$, $R_b(x)$ is constant over the translates with $a_x>0$.

For necessity, compare the positive input to its free rotation. All terms in the displayed sum are nonnegative, so equality forces every supported pair to agree. For sufficiency, take the quotient of the two phase fields. Multiplying both terms of each active difference by the same unit scalar preserves its norm. In particular support connectivity is sufficient. The quantifier over all possible recorded edge values matters. Accidental cancellations at an individual edge assignment are not excluded.

For [R2.H2](https://github.com/lefttosolve2/open-math-agents/pull/388015), $U$ consists of the 24 nonzero shifts. See [the two-ququint example](Coarse.md) for a failure when both axes are measured. Failure of determination alone says nothing about a universal lower bound.

The test was motivated by SevenProbe, a diagnostic using [OpenAI's protocol definitions](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Protocol.lean). These proofs import Mathlib alone at the base. They do not apply a classical entropy comparison to stabilizer purity. For the related topic of relative phases on graphs see [Phase retrieval with polarization](https://arxiv.org/abs/1210.7752).

Replay with `bash replay.sh PhaseBudget PhaseRecovery RecoveryCheck`. The two mathematical modules can also be checked independently of the ququint definitions.
