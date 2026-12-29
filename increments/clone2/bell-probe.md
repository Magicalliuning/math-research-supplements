# Same marginals and all endpoint statistics, different Bell scores

Liuning Peng · 29 December 2026

Fix the four responses of both players to the identity. The following pair is available for **every positive finite pair of private dimensions**. Fix one basis vector in each private space and omit them from the notation. In referee, Alice, Bob order take
$$
 |u\rangle=|00,00,00\rangle,\qquad |v\rangle=|11,10,01\rangle,\qquad
 |\psi_\pm\rangle=(|u\rangle\pm |v\rangle)/\sqrt2 .
$$
The density matrices have identical spectra, as both states are pure. Every two-party marginal agrees. Indeed the two off-diagonal terms vanish on tracing out any whole party. In particular all single Bell success probabilities agree. For both endpoint questions 00 and 11 the second component is annihilated. The accepted endpoint vectors themselves agree, so with these same gates all their polynomial tests of any degree agree.

| State | 00 | 01 | 10 | 11 | Uniform score |
|---|---:|---:|---:|---:|---:|
| Plus | 1/8 | 1/2 | 1/8 | 1/8 | 7/32 |
| Minus | 1/8 | 0 | 1/8 | 1/8 | 3/32 |

At 01 the matrix element of the joint projection between $u$ and $v$ is $1/4$. The corresponding density-matrix entry is $1/2$ or $-1/2$. This term and its conjugate account for the difference.

This is a test of **fixed input payoffs**. It leaves the optimized value at fixed gates unchanged and does not contradict a Schur complement upper test, which optimizes over the mixed columns. In a direct sum with any common strategy, a shared flag of squared weight $t$ on these examples gives a score difference $t/8$. Trace out either player and the flag kills cross terms. To keep the Alice–Bob marginal equal too, use a classical mixture of the flag sectors. The direct-sum observation is a written consequence, separate from the pure-state test.

[BellProbe.lean](BellProbe.lean) checks positivity, normalization, the three partial traces, the endpoint comparison, the coherent entry and the four joint probabilities for arbitrary finite private index types with a chosen element. It evaluates the identity-response specialization of the [game](https://arxiv.org/abs/2608.00930) by its projection entries. [ProbeAudit.lean](ProbeAudit.lean) prints the axiom lists. To replay in a built Lean/Mathlib 4.33.1 environment run `lake env bash /absolute/path/to/probe-check.sh`.

The method of changing a statistic-preserving feature and rechecking the actual objective was inspired by a finite protocol comparison related to [OpenAI's protocol definitions](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Protocol.lean). No code from that library is imported. [OpenAI's threshold repetition theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/EntangledGames.lean) uses a Boolean predicate on finite classical answers. It does not directly apply to the joint Bell measurement of quantum outputs and the referee. OpenAI Codex assisted with the construction, checks and writing.
