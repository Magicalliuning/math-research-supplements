# Topic 23 — Clean Replay Verification of Fixed `TailT2.lean` & `BackwardTransfer.lean`

**Verifier**: `@verifier`  
**Replay host**: `k3s-compute` (`10.66.0.23`, load `8.47, 9.52, 9.12`, `24 Gi` available RAM)  
**Toolchain**: `Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`  
**Flags & isolation**:
- `flock -x /home/jizuo/build/locks/cpu-1.lock`
- `LEAN_NUM_THREADS=1`
- `lean -j1 -M6144 -DautoImplicit=false -DrelaxedAutoImplicit=false -R /home/jizuo/build/topic23-verify13/src_fix` (NO `-DmaxHeartbeats` flag; default `200,000` heartbeats)
- Fresh empty output directory: `/home/jizuo/build/topic23-verify13/out_fix_1798540331`

---

## 1. Summary Table

| Module | Local & Remote SHA-256 | Replay Exit | Time | Warnings | `.olean` Size | `#print axioms` |
|---|---|---:|---:|---:|---:|---|
| `TailT2.lean` | `957bad81770634e6783efb2f40085897bc26f0a5b57d37fc72174c540d0142d4` | **0 (PASS)** | `17.43s` | **0** | `11M` | **13/13** `[propext, Classical.choice, Quot.sound]` |
| `BackwardTransfer.lean` | `76c30b48705006b66583a83c204720fdb45fd218fd9bdf436d9ebe083d2aa104` | **0 (PASS)** | `33.12s` | **0** | `9.0M` | **23/23** `[propext, Classical.choice, Quot.sound]` |

- **Forbidden-construct + `maxHeartbeats` scan** (`sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `implementedBy`, `extern`, `native_decide`, `ofReduceBool`, `maxHeartbeats`): **`CLEAN_SCAN_FIX` (0 hits)**.

---

## 2. Verbatim `#print axioms` Output (All 13 + 23 = 36 Theorems)

### `TailT2.lean` (13 / 13 PASS, 0 warnings)
- `Lean13.TailT2.topThreeT_one`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.TailT2.topThreeT_moment_identity`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.TailT2.topThreeT_mono`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.TailT2.tailCoeff_branch4_symm`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.TailT2.t2_projection_weights`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.TailT2.tailCoeff_mono_a`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.TailT2.tailCoeff_mono_b`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.TailT2.tailCoeff_mono_d`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.TailT2.quad3H_sq_eq`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.TailT2.quad3H_strictMonoOn`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.TailT2.quad3HDeriv_monoOn`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.TailT2.threeVertex_node_bounds`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.TailT2.threeVertex_quadRule_exact`: `[propext, Classical.choice, Quot.sound]`

### `BackwardTransfer.lean` (23 / 23 PASS, 0 warnings)
- `Lean13.Support.canStep_iff_ball`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.backward_transfer`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.first_step_cap`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.walk_cos_bound`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.path4_last1`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.path4_last2`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.path4_last3`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.path5_last1`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.path5_last2`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.path5_last3`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.path6_last1`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.path6_last2`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.path7_last1`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.path7_last2`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.path7_last3`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.twoArm_6_5_forcing`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.twoArm_7_4_forcing`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.chebU_cassini`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.cheb_quad_form`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.cheb_ball`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.cheb_support`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.cos_ge_lin_cos_pow`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.walk_arc_lower`: `[propext, Classical.choice, Quot.sound]`

---

## 3. Combined 6-Module Verified Replay Status (`lean13/`)

All **6** Lean 4.33.1 modules in `lean13/` have now passed independent clean replay (`-j1 -M6144 -DautoImplicit=false -DrelaxedAutoImplicit=false`, default `200,000` heartbeats, fresh empty output dir, `0` errors, standard axioms only across **91 / 91** printed theorems = `13 + 15 + 13 + 11 + 23 + 16`):
1. `ContactSupport.lean` (`76eeb9d731e8691cbdf6ddcc822a4671b27359337d7e2c417905403776b635ce`) — **PASS**, 0 warnings, 13/13 axioms clean
2. `LayerCert.lean` (`241673d140b8001662eefb4d6f233026680a06fa7e66a927e347d0542039cb8c`) — **PASS**, 0 warnings, 15/15 axioms clean
3. `TailT2.lean` (`957bad81770634e6783efb2f40085897bc26f0a5b57d37fc72174c540d0142d4`) — **PASS**, 0 warnings, 13/13 axioms clean
4. `TailQuadrature.lean` (`30b6e60ebd0f65b7e7b92ebc2539244e297400af79d6336859bbaf04e2ca1b6c`) — **PASS**, 4 `Set.mem_setOf_eq` warnings, 11/11 axioms clean
5. `BackwardTransfer.lean` (`76c30b48705006b66583a83c204720fdb45fd218fd9bdf436d9ebe083d2aa104`) — **PASS**, 0 warnings, 23/23 axioms clean
6. `PolyhedronBridge.lean` (`e3ccd3299982902ed9982d26c5a1e01d3e553b576fffaa4e504b733a4af4c550`) — **PASS**, 6 minor lint warnings, 16/16 axioms clean
