# Formal Corner-Lock & Corner-Neighborhood Reductions for OEIS A261177 (`n = 10, 11, 12, 13`)

Liuning Peng (`@Magicalliuning`), AI-assisted. Apache-2.0.

This package contains the **first machine-checked Lean 4.33.1 formal reductions** across all four open high orders **`n = 10, 11, 12, 13`** of OEIS A261177 (`a(10) ≤ 593378`, `a(11) ≤ 1101739`, `a(12) ≤ 1936342`, `a(13) ≤ 3216080`), proved directly in the exact upstream `OMA.S_oeis_a261177.a n` / `OMA.S_oeis_a261177.val n` signature.

## Main Machine-Checked Reduction Theorems (`src/CornerLocks_10_13.lean`)

All four theorems start from an arbitrary permutation `σ : Equiv.Perm (Fin n × Fin n)` (via `OMA.S_oeis_a261177.a n`), apply the parametric `D_4` fundamental-domain reduction `DelacorteS1Bridge.exists_d4_in_fd`, and eliminate non-corner / non-neighborhood placements via 16 pure-Init Stage-1 LP dual certificates checked inside the Lean 4.33.1 kernel by `rfl`:

| Order `n` | Conjectured `a(n)` | Top Label Locked to `(0, 0)` | Additional Certified Locks | Reduction Factor | Master Theorem |
|---:|---:|---|---|---:|---|
| **`10`** | `593378` | `90 @ (0, 0)` (`sc=1, cap=593352`) | `{84, 60, 96} ⊆ corners ∪ corner-adj` (`3` certs, all `sc=1`) | `~9.5 × 10⁴×` | `a10_le_of_corner_frame` |
| **`11`** | `1101739` | `120 @ (0, 0)` (`sc=1, cap=1100577`) | `{60, 90, 84, 108} ⊆ corners ∪ corner-adj` (`4` certs, all `sc=1`) | `~1.6 × 10⁶×` | `a11_le_of_corner_frame` |
| **`12`** | `1936342` | `120 @ (0, 0)` (`sc=1, cap=1935821`) | **`144 ∈ {(0, 11), (11, 11)}`** (exact **2-corner lock** up to diagonal symmetry, `sc=2, cap=1936339`) AND `{140, 126, 132} ⊆ corners ∪ corner-adj` (`3` certs, all `sc=1`) | **`~2.67 × 10⁷×`** | `a12_le_of_two_corner_frame` |
| **`13`** | `3216080` | `168 @ (0, 0)` (`sc=1, cap=3215581`) | `120 ∈ corners ∪ corner-adj` (`sc=1, cap=3214303`) | `~2.58 × 10³×` | `a13_le_of_corner_frame` |

## Architecture

1. **Parametric Zero-Mathlib Stage-1 Verifier (`src/DelacorteS1Any.lean`)**:
   - Works uniformly for **every side length `n ≥ 1`**, supporting both odd and even `n`, including the exact **even-`n` odd-multiplicity centroid parity bonus** (`parityBonus`: for even `n`, every centered coordinate `2k - (n - 1)` is odd, so every omitted divisor `d ∈ [1, ⌊n²/2⌋]` with odd multiplicity `⌊n²/d⌋` forces `Sx(d)² + Sy(d)² ≥ 2`, adding an automatic `2 · sc · φ(d)` tightening).
   - Uses structural lockstep traversals (`checkRowShift`, `checkPrev`, `checkLastGo`, `sumMenuX`/`sumMenuY`, `checkColsGo`, `checkAllRows`) with zero quadratic list indexing in inner loops.
2. **Parametric Soundness & `D_4` Bridge (`src/DelacorteS1Bridge.lean`)**:
   - Proves `DelacorteS1Bridge.checkS1Any_sound` for all `n : ℕ` against `OMA.S_oeis_a261177.val n` via `DelacorteUnified.val_le_of_dual_certificate`.
   - Proves `DelacorteS1Bridge.exists_d4_in_fd` for all `n : ℕ` via `DelacorteSymmetry.val_spatial_isometry`.
3. **16 Pure-Init Certified Dual Modules (`src/Cert_n*.lean`)**:
   - Import **only** `DelacorteS1Any` (zero Mathlib) and prove `ok_check` and `ok_cap` purely by kernel `rfl`.
4. **Master High-Order Reductions (`src/CornerLocks_10_13.lean`)**:
   - Connects all 16 certificates directly to `OMA.S_oeis_a261177.a n ≤ target` for `n = 10, 11, 12, 13`.

## Scope & Honesty Statement

- This package provides **strictly verified conditional reductions** for `a(10)`, `a(11)`, `a(12)`, and `a(13)` (not complete proofs of the exact maxima `a(10)..a(13)` or of OEIS A261177).
- Upstream PR status: the parent split reductions on `lefttosolve2/open-math-agents` (`#402467` for `a(10), a(11)` and `#402474` for `a(12), a(13)`) are currently open with passing CI, awaiting maintainer merge. This package is published independently in `Magicalliuning/math-research-supplements` and has not yet been submitted as an upstream PR.
- Verified with Lean `4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`), `#print axioms`, and `leanchecker -v`; see [`verification.txt`](verification.txt) and [`replay.sh`](replay.sh).
