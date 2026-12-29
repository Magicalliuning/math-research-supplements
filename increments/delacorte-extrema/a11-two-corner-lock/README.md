# Parametric Stage-2 Engine & Unique Diagonal-Corner Lock for `a(11) ≤ 1101739` (`OEIS A261177`)

Liuning Peng (`@Magicalliuning`), AI-assisted. Apache-2.0.

This increment introduces a **general arbitrary-`n` zero-Mathlib Stage-1/Stage-2 dual certificate verifier** (`DelacorteS2Core` / `DelacorteS2Check` / `DelacorteS2Bridge`) supporting all side lengths `n ≥ 1` (both odd and even `n`), and applies it directly in the upstream `OMA.S_oeis_a261177.a 11` / `OMA.S_oeis_a261177.val 11` specification to collapse **`a(11) ≤ 1101739`** to a **SINGLE UNIQUE diagonal 2-corner frame**:

- **Theorem `A11TwoCornerLock.a11_kill_L60_noncorner`**: Under `120 @ (0, 0)`, every `11×11` Delacorte square with `60` outside the three remaining corners `{(0, 10), (10, 0), (10, 10)}` satisfies `val 11 ≤ 1101739` (certified by a single exact-integer Stage-2 certificate `Cert_n11_L60_corners_S2`: LP bound `1101735.6514`, integer cap `1101738 < 1101740`, scale `16`).
- **Theorem `A11TwoCornerLock.a11_kill_L60_adj`**: Under `120 @ (0, 0)`, placing `60` in an adjacent corner `(0, 10)` (or symmetrically `(10, 0)`) satisfies `val 11 ≤ 1101739` (certified by a single pure Stage-1 certificate `Cert_n11_L60_adj_S1`: LP bound `1100812.214`, integer cap `1100838 < 1101740`, scale `1`, margin `927`).
- **Master Theorem `A11TwoCornerLock.a11_le_of_unique_diagonal_frame`**: Combining both new certificates with `CornerLocks_10_13.a11_le_of_corner_frame` and `D_4` dihedral symmetry, proving `OMA.S_oeis_a261177.a 11 ≤ 1101739` reduces strictly to `11×11` bijections `q` satisfying:
  1. `q 119 = (0, 0)` (label `120` in corner `(0, 0)`),
  2. **`q 59 = (10, 10)`** (label `60` **uniquely** in the diagonally opposite corner `(10, 10)`), and
  3. `isCornerOrAdj 11 (q 89) ∧ isCornerOrAdj 11 (q 83) ∧ isCornerOrAdj 11 (q 107)` (`{90, 84, 108}` within Manhattan distance `≤ 1` of a corner).

This collapses the ordered 2-label placement space `(120, 60)` by the full **`14,520×`** to one unique diagonal frame, and collapses the 5-label placement space `(120, 60, 90, 84, 108)` by **`> 3.3 × 10^7×`** (`2.38 × 10^{10} → ≤ 720` placements).

## Structure

- `src/DelacorteS2Core.lean`: zero-Mathlib (`Init`-only) parametric definitions and lemmas for `coord n`, `radCell n`, `scoreLHS n`, 1D prefix-potential bands, and 2D exact pair/triple bands (`BandAny.b0/b1/b2/b3`) for arbitrary `n ≥ 1`.
- `src/DelacorteS2Check.lean`: zero-Mathlib soundness proofs (`checkS1_sound`, `checkS2_sound`, `checkS1S2_kill`, plus chunked `checkS2NoBands` / `checkS2_of_parts`).
- `src/Cert_n11_L60_corners_S2.lean`: pure-`Init` kernel-`rfl` verified Stage-1 + Stage-2 exact-integer certificate (`264.3 KiB`, scale `16`, integer cap `1101738 < 1101740`).
- `src/Cert_n11_L60_adj_S1.lean`: pure-`Init` kernel-`rfl` verified Stage-1 exact-integer certificate (`81.8 KiB`, scale `1`, integer cap `1100838 < 1101740`).
- `src/DelacorteS2Bridge.lean`: exact parametric soundness bridge (`four_val_eq_scoreLHS`) for all `n ≥ 1` directly against `OMA.S_oeis_a261177.val n`.
- `src/A11TwoCornerLock.lean`: main formal reduction theorems (`a11_kill_L60_noncorner`, `a11_kill_L60_adj`, `a11_le_of_unique_diagonal_frame`).
- `emit_a11_s2.py`: deterministic generator from HiGHS dual LP solutions to exact integer certificates and chunked Lean files.

## Scope & Honesty Statement

- This package proves an **unconditional reduction** of `OMA.S_oeis_a261177.a 11 ≤ 1101739` to the unique diagonal 2-corner frame `(120@(0,0), 60@(10,10))` with `{90, 84, 108}` corner/corner-adjacent; it does **not** yet close the remaining `≤ 720` completions of `a(11) = 1101739`.
- Independently verified under Lean `4.33.1` + Mathlib (`-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`), `#print axioms` (`[propext, Classical.choice, Quot.sound]` only; zero `sorry`, zero `native_decide`, zero custom axioms), and `leanchecker -v A11TwoCornerLock` (`10.17s`); see [`verification.txt`](verification.txt) and [`replay.sh`](replay.sh).
