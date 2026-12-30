# Concrete Gaussian-Rational No-Go Witnesses for Degrees $k = 2$ and $k = 3$

This Lean 4.33.1 + Mathlib module formalizes two explicit $d = (1, 1)$ Gaussian-rational unitary strategies (constructed via exact Cayley transforms over $\mathbb{Z}[i]$) directly on the literal physical model `Clone2.Physical.omega2` / `PhysPairs s` of [`physical/`](../physical):

- **`WitnessK2.lean`**: A single explicit $d = (1, 1)$ unitary strategy $(U_{\mathrm{K2}}, V_{\mathrm{K2}})$ and pure endpoint vector $\hat{v} \in \mathrm{EndSpace}(1, 1)$ certifying:
  1. `Ustrat_unitary`, `Vstrat_unitary`: exact unitarity via integer Cayley identities verified by `decide +kernel`.
  2. `k2_negative_control` and `k2_true_excess_neg`: $\lambda_{\max}(\mathcal{G}(U_{\mathrm{K2}}, V_{\mathrm{K2}}) - 4I) \le 5.197 < s$ via an exact integer Cholesky / $\ell_1$-diagonal-dominance certificate, proving that this strategy strictly obeys the three-cycle score bound.
  3. `no_degree2_interval_majorant`: its realized spectral pair $z \in \mathrm{PhysPairs}(s)$ strictly violates the unique cycle-tight degree-2 interval majorant $q_2$, ruling out **every** degree-2 polynomial $p \in \mathbb{R}[X]$ ($\deg p \le 2$) that majorizes $1/(s-x)$ on $[-2, 2]$ and holds on $\mathrm{PhysPairs}(s)$ (even for a single instance, and a fortiori universally).
- **`WitnessK3.lean`**: A second explicit $d = (1, 1)$ Gaussian-rational unitary strategy $(U_{\mathrm{K3}}, V_{\mathrm{K3}})$ and pure endpoint vector $\hat{v} \in \mathrm{EndSpace}(1, 1)$ certifying:
  1. `Ustrat_unitary`, `Vstrat_unitary`: exact unitarity.
  2. `k3_negative_control` and `k3_true_excess_neg`: $\lambda_{\max}(\mathcal{G}(U_{\mathrm{K3}}, V_{\mathrm{K3}}) - 4I) \le 5.197 < s$ (strictly below the three-cycle bound).
  3. `no_degree3_interval_majorant`: its realized spectral pair $z \in \mathrm{PhysPairs}(s)$ strictly violates the unique cycle-tight degree-3 interval majorant $q_3$, ruling out **every** degree-3 polynomial $p \in \mathbb{R}[X]$ ($\deg p \le 3$) that majorizes $1/(s-x)$ on $[-2, 2]$ and holds on $\mathrm{PhysPairs}(s)$.

## Files

- `Cayley.lean` (1,406 lines): Exact $\mathbb{Z}[i]$ arithmetic (`GI`), integer Cayley unitarity (`cayley_unitary_of_int`), exact $d = (1, 1)$ block formulas (`block_B00_eq`–`block_M23_eq`), $\ell_1$-diagonal-dominance PSD certification (`hermitian_posSemidef_of_l1_dd`, `gram_le_of_gi_cert`, `true_excess_neg_of_gram_le`), exact cubic root brackets (`cubic_root_bounds`), and degree-2 / degree-3 interval-majorant no-go bridges (`full_q2_eq`, `full_q3_eq`, `no_deg2_of_witness`, `no_deg3_of_witness`).
- `WitnessK2.lean` (1,246 lines): Explicit $k = 2$ Gaussian-rational witness, negative control, and `no_degree2_interval_majorant`.
- `WitnessK3.lean` (1,337 lines): Explicit $k = 3$ Gaussian-rational witness, negative control, and `no_degree3_interval_majorant`.
- `Audit.lean` (27 lines): `#print axioms` audit for all 24 exported theorems.
- `gen_witness.py`: Deterministic generator script for `WitnessK2.lean` and `WitnessK3.lean`.
- `replay.sh`: Self-contained clean scratch-directory replay compiling `duality/*`, `normal/*`, `physical/*`, and `witness_k3/*` from scratch.

## Verification Scope & Honest Status

- **Clean independent replay**: `bash witness_k3/replay.sh` verified cleanly in a fresh temporary build directory under Lean `4.33.1` + Mathlib (`182.77s`, peak RSS `3.71 GB`).
- **Axioms**: All 24 audited declarations depend solely on `[propext, Classical.choice, Quot.sound]`, with zero `sorry` and zero custom axioms.
- **Scope**: These witnesses establish unconditionally that the minimum possible degree for any polynomial interval majorant closing $\omega_2 \le (4+s)/16$ on `PhysPairs s` is at least $k \ge 4$. Whether a degree-4 (or higher-degree) majorant suffices on all of `PhysPairs s`, and the exact value of $\omega_2$, remain open.
