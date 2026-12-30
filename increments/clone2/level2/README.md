# A level-two sum-of-squares bound for the unrestricted two-copy cloning game

Liuning Peng · [ORCID](https://orcid.org/0009-0004-2819-1782) · 30 December 2026

For the [game of Naig and Fenner](https://arxiv.org/abs/2608.00930v1), let $s>2$ satisfy $s^3-2s^2-17s+2=0$. Then

$$
\frac{4+s}{16}\le\omega_2\le
\frac{143826818458724164747}{250000000000000000000}
=0.575307273834896658988.
$$

[Theorem.lean](sos_l2/Theorem.lean) proves this bracket for [the physical supremum](../physical/Game.lean) in Lean. The upper bound uses arbitrary positive finite private dimensions, density matrices and unitary responses depending on both question bits. No stationarity or differentiability hypotheses enter. The result sharpens our [previous end-to-end proof](../sos_l1x1). The [smaller 0.57488965756 bound](../gram) uses additional written arguments and exact computational checks. The unrestricted exact value is still open.

For clarity, the cubic root lies between 5.1970 and 5.1971. The range 5.1971 to 5.1972 in the older level-one notes was a transcription error. The earlier rational bound $179978251476379/312500000000000$ is exactly $0.5759304047244128$. A decimal rounded down should not replace this upper bound in an inequality. The Lean statements use the cubic equation and the rational constants directly.

## Verification

The certificate uses the [Pauli operators](../sos/PauliAlgebra.lean), [symmetrized real moments](../sos/Symmetry.lean) and [word reductions](../sos/CertBridge.lean) of the earlier proof. In the notation there, let $p$ be the score of a unit vector, $A,B$ the two accepted-vector masses, and $S=10^{11}$. The Cauchy inequality gives a lower estimate $16S^2p^2$ for the objective. Add the five positive squares in blocks of 90, 69, 8, 43 and 1 columns. The first two final coefficients multiply $A$ and $B$ with $A+B=2p$. Every remaining absolute moment is at most $A+B$. The maximum of the first two coefficients plus the sum of the other absolute coefficients is the integer

$$
46024581906791732719040.
$$

Dividing by $8S^2$ gives the upper endpoint. The zero-score case needs no division by the score.

The [sparse verifier](sos/FastBridge.lean) is isolated from the earlier implementation so its tree constructors do not change any old proofs. It checks the tag lookups, sparse addition, prefix updates, merges and moment evaluation. The five blocks use 390 chunks. [The final proof](sos_l2/Theorem.lean) checks the exact merged tree and integer total in the kernel. Only the integer data are needed from the numerical search. No claim about the optimum of the underlying semidefinite relaxation is needed.

From a built Mathlib v4.33.1 workspace, run `lake env bash /absolute/path/to/level2/replay.sh`. This uses a fresh output directory and one Lean worker, compiling the dependencies and all 421 modules in this directory. The last module runs [16 axiom checks](sos_l2/Audit.lean).

## Validation scope

This is the previously compiled author version. The recorded build of the 420 certificate modules ends in the numerical theorem, the two-sided bracket and 16 axiom reports. Only `propext`, `Classical.choice` and `Quot.sound` or subsets occur. The 439 source hashes, including the shared dependencies and the stand-alone sparse engine, were compared against the verification workspace. The original build used incremental compilation. It is distinct from a fresh full replay. A separate clean replay of a namespace-isolated variant reached a kernel memory limit during one chunk. Its four largest adjacent two-row checks are now split and have passed individually. We have not claimed a completed independent replay of this entire certificate or platform acceptance.

This directory keeps the original Lean sources, including their module names. Its copy of `sos.FastBridge` is an extension with a sparse accumulator. The earlier level-one certificate uses the original engine one directory higher. The replay script builds in isolation to avoid any module-name conflict. Some kernel reductions in the original version require more than 7,800 MiB.

## Sources and assistance

The three-cycle is credited to skippyssk and its value to Chucheng Xiang and Ronak Patel. See the [prior results and comparisons](https://github.com/nazeeh111/open-physics/blob/8af1d17f3744/problems/two-copy-cloning/PRIOR.md) and [Abdul-Hadi's signed moment approach](https://github.com/nazeeh111/open-physics/blob/8af1d17f3744/problems/two-copy-cloning/paper/retained.tex). The present certificate uses only the finite symmetry and positive-square part of this line of work. AI tools including Antigravity and OpenAI Codex assisted with search, code generation, formalization, verification and writing.
