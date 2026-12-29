# `sos_l1x1/` — Unconditional Zero-Derivative Level-1×1 SOS Upper Bound on `Clone2.Physical.omega2`

Formal Lean 4.33.1 + Mathlib end-to-end proof of a sharpened **unconditional** upper bound on the exact unrestricted finite-dimensional two-copy quantum cloning game value `Clone2.Physical.omega2`:

$$\frac{4 + s}{16} \;\le\; \omega_2 \;\le\; \frac{179978251476379}{312500000000000} \;\approx\; 0.575930404724 \;<\; 0.57594 \;<\; 0.57734 \;<\; 0.595695,$$

where $s \in (5.1971, 5.1972)$ is the unique real root $> 2$ of $s^3 - 2s^2 - 17s + 2 = 0$, $\frac{4+s}{16} \approx 0.574815156$ is the achieved 3-cycle lower bound (`Clone2.Physical.cycle_lower_bound`), `0.57734` is our prior Level-1 formal bound (`sos/CertL1.lean`), and `0.595695` is the published bound of Naig & Fenner (arXiv:2608.00930). This cuts the formally proven upper-bound gap above $\omega_* = (4+s)/16$ by more than $2.2\times$ (`+2.524e-3` $\to$ `+1.115e-3`).

## Key Properties
- **Directly on the literal physical game**: Proves the bound for **all** positive finite local private dimensions `dA, dB > 0`, **all** density matrices $\rho \succeq 0$ with $\operatorname{Tr}(\rho) = 1$, and **all** unitary strategies $(U, V)$ via `Clone2.Physical.omega2`.
- **Zero external assumptions**: Uses **zero** $SO(3) \times SO(3)$ rotation derivatives, **zero** continuous Haar integrals, and **zero** stationarity / trial / skew hypotheses (`labels = []` in `verify.py` terminology).
- **Pure-kernel verification engine (`sos/FastBridge.lean`)**: Replaces $O(T)$ `Array` copying and full orbit enumeration with fixed-depth binary trees (`IntTree`, `ValTree`), injective word packing (`packAB`), 16-bucket 1-step orbit-witness trees (`CertTree` / `KeyTree`), `List ℤ` dot products (`dotList`), wire-aware `relOrbitN`, and associative chunk merging (`addChunkRows_append_merge`).
- **Zero `sorry`, zero `native_decide`**: All 147 certificate modules (5,818 1-step orbit witnesses across 16 buckets, 1,454 canonical moments, 6 $S_3 \times S_3$ irrep Gram blocks totaling 350 columns, and 173,672 Pauli-word orbit updates split into 116 chunks) are checked strictly with `decide +kernel`, and `Audit.lean` verifies every theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.

## Scope & Honest Status
- This increment is an **unconditional upper-bound tightening** (`ω₂ ≤ 0.575930404724`); it does **not** prove the conjectured exact value $\omega_2 = (4+s)/16 \approx 0.574815156$.

## Clean Scratch Replay
Verified end-to-end from scratch across all 168 Lean 4.33.1 modules (`duality/*`, `normal/*`, `physical/*`, `sos/*`, `sos_l1x1/*` through `Audit.lean`) on `k3s-compute` (`JOBS=3 LEAN_MEM_MB=8192`): `877.23s` wall-clock, peak RSS `6.59 GB`, exit code `0`, all 27 audited theorems strictly within `[propext, Classical.choice, Quot.sound]`.

Run from any checkout with Lean 4.33.1 + Mathlib on `LEAN_PATH`:
```bash
bash sos_l1x1/replay.sh          # sequential (JOBS=1)
JOBS=3 bash sos_l1x1/replay.sh   # parallel bucket/chunk verification
```
