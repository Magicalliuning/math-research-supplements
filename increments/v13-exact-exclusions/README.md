# Topic 23 — 13-Vertex Mono-Unstable Polyhedron: Zero-Float Verified Exclusions (`89 / 159` Remaining `Pd` Trees)

## Honest Status
- **Scope**: Rigorous, zero-float arbitrary-precision exclusions of **89 / 159** (`56.0%`) surviving 13-vertex rooted blocking trees from the Dec 27 `remainingPd` checkpoint (`remainingPd_copy.tsv`) for the open `13` vs `14` minimum-vertex frontier of 3D homogeneous solid mono-unstable convex polyhedra (`IsMonoUnstable V G R`).
- **Open remainder**: **70 / 159** trees remain open (not yet zero-float verified); the full `V_U = 14` lower bound is **not** claimed resolved by this increment.
- **Verification standard**: Every one of the 89 published certificates in `certs_gz/` has been independently verified in **100% pure Python arbitrary-precision integer arithmetic (`S = 2^60`, zero floating-point operations)** by `wave1_before_exact_verify.py` (for `topic23_before_cert_v1` & `topic23_near_cert_v1`, with strict `shifted == 1` guard on `use_before`) or `wave1_twoarm_exact_verify.py` (for 5D `topic23_twoarm_cert_v1`), and passed **5/5 or 6/6 adversarial tamper-rejection tests** (`receipts/tid*.verified.json`).
- **By certificate format**: `{'topic23_before_cert_v1': 89}`.

## Breakdown by `(d, h)` (`89 / 159` Verified)
| `(d, h)` | Verified / Total | Status |
|---|---:|---|
| `d=10, h=10` | **20 / 21** | open: [15] |
| `d=10, h=9` | **2 / 4** | open: [75, 4781] |
| `d=10, h=8` | **9 / 11** | open: [605, 4841] |
| `d=10, h=7` | **42 / 52** | open: [5342, 5369, 5370, 5373, 5381, 5394, 5413, 5439]... |
| `d=11, h=11` | **8 / 10** | open: [9, 10] |
| `d=11, h=10` | **8 / 11** | open: [12, 4775, 4776] |
| `d=11, h=9` | **0 / 11** | open: [67, 4777, 4779, 4782, 4786, 4791, 4797, 4804]... |
| `d=11, h=8` | **0 / 11** | open: [260, 4831, 4832, 4835, 4843, 4856, 4875, 4901]... |
| `d=11, h=7` | **0 / 11** | open: [758, 5023, 5024, 5025, 5030, 5051, 5090, 5154]... |
| `d=11, h=6` | **0 / 10** | open: [5520, 5521, 5522, 5523, 5533, 5587, 5695, 5877]... |
| `d=12, h=12` | **0 / 1** | open: [0] |
| `d=12, h=11` | **0 / 1** | open: [4766] |
| `d=12, h=10` | **0 / 1** | open: [4767] |
| `d=12, h=9` | **0 / 1** | open: [4778] |
| `d=12, h=8` | **0 / 1** | open: [4833] |
| `d=12, h=7` | **0 / 1** | open: [5026] |
| `d=12, h=6` | **0 / 1** | open: [5524] |

## Clean Independent Replay
```bash
# 1. Self-test zero-float trig/Machin/Chebyshev primitives:
python3 wave1_exact_verify.py --self-test

# 2. Replay any `before`/`near` certificate with adversarial tamper checks (examples: tid=24 and tid=4774):
gzip -dkc certs_gz/tid24.json.gz > /tmp/tid24.json
python3 wave1_before_exact_verify.py /tmp/tid24.json --tamper-test

gzip -dkc certs_gz/tid4774.json.gz > /tmp/tid4774.json
python3 wave1_before_exact_verify.py /tmp/tid4774.json --tamper-test

# 3. Replay any 5D two-arm certificate (if present, e.g. tid=5524):
# gzip -dkc certs_gz/tid5524.json.gz > /tmp/tid5524.json
# python3 wave1_twoarm_exact_verify.py /tmp/tid5524.json --tamper-test

# 4. Verify SHA256 integrity of all published files:
sha256sum -c SHA256SUMS
```

## Provenance
- Formal Lean 4.33.1 + Mathlib foundation (`7 <= V_U <= 14`, 16 modules, zero `sorry`) is published in `lean/` of this repository and open upstream PR `#399578` on `lefttosolve2/open-math-agents`.
- `certs_gz/*.json.gz` are gzip-compressed exact certificates whose uncompressed SHA-256 digests match `receipts/tid*.verified.json` and `verified_manifest.json`.
