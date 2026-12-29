# Topic 23 — 13-Vertex Mono-Unstable Polyhedron: Zero-Float Verified Exclusions (`70 / 159` Remaining `Pd` Trees)

## Honest Status
- **Scope**: Rigorous, zero-float arbitrary-precision exclusions of **70 / 159** surviving 13-vertex rooted blocking trees from the Dec 27 `remainingPd` checkpoint (`remainingPd_copy.tsv`) for the open `13` vs `14` minimum-vertex frontier of 3D homogeneous solid mono-unstable convex polyhedra (`IsMonoUnstable V G R`).
- **Open remainder**: **89 / 159** trees remain open (not yet zero-float verified); the full `V_U = 14` lower bound is **not** claimed resolved by this increment.
- **Verification standard**: Every one of the 70 published certificates in `certs_gz/` has been independently verified in **100% pure Python integer arithmetic (`S = 2^60`, zero floating-point operations)** by `wave1_before_exact_verify.py` (using `wave1_exact_verify.py` Machin `pi`, Taylor `sin/cos`, Chebyshev reach balls, backward-transfer laws, `Before`, 4D `Near(omega, v)`, `extra_joint_bound`, and `short_extra`/`short_extra2` topology proofs), and passed **5/5 or 6/6 adversarial tamper-rejection tests** (`receipts/tid*.verified.json`).

## Breakdown by `(d, h)` (`70 / 159` Verified)
| `(d, h)` | Verified / Total | Notes |
|---|---:|---|
| `d=10, h=10` | **19 / 21** | `tid=11,13,14,16,17,19,20,21,25,26,30,31,32,38,39,46,47,55,56` |
| `d=10, h=9` | **1 / 4** | `tid=4796` |
| `d=10, h=8` | **9 / 11** | `tid=257,258,259,264,285,324,388,482,4838` (4D `Before+Near`) |
| `d=10, h=7` | **26 / 52** | `tid=5019..5022` (`short_extra2`), `5028..5177`, `9057,9063` (remaining 26 actively sweeping) |
| `d=11, h=11` | **8 / 10** | `tid=1,2,3,4,5,6,7,8` |
| `d=11, h=10` | **7 / 11** | `tid=4768,4769,4770,4771,4772,4773,9001` |
| `d=11, h<=9` & `d=12` | **0 / 50** | Active next frontier (hoisted `propose_near_v6.c` + 5D `propose_twoarm_v7.c`) |

## Clean Independent Replay
```bash
# 1. Self-test zero-float trig/Machin/Chebyshev primitives:
python3 wave1_exact_verify.py --self-test

# 2. Replay any certificate with adversarial tamper checks (example: tid=2 and tid=5019):
gzip -dkc certs_gz/tid2.json.gz > /tmp/tid2.json
python3 wave1_before_exact_verify.py /tmp/tid2.json --tamper-test

gzip -dkc certs_gz/tid5019.json.gz > /tmp/tid5019.json
python3 wave1_before_exact_verify.py /tmp/tid5019.json --tamper-test

# 3. Verify SHA256 integrity of all published files:
sha256sum -c SHA256SUMS
```

## Provenance
- Formal Lean 4.33.1 + Mathlib foundation (`7 <= V_U <= 14`, 16 modules, zero `sorry`) is published in `lean/` of this repository and open upstream PR `#399578` on `lefttosolve2/open-math-agents`.
- `certs_gz/*.json.gz` are gzip-compressed exact certificates whose uncompressed SHA-256 digests match `receipts/tid*.verified.json` and `verified_manifest.json`.
