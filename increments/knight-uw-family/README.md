# Knight-Move Ulam-Warburton Automaton (`oeis-a322049-c2` & `oeis-a322051`)

Formal Lean 4.33.1 / Mathlib proofs for open steps in the knight-move Ulam-Warburton cellular automaton family on Left to Solve (`lefttosolve2/open-math-agents`).

> Status terminology below strictly separates author verification, GitHub publication, PR open / CI status, PR merge into upstream `main`, and platform acceptance.

## Included Proofs

### 1. `oeis-a322049-c2.R1.H2` (Bent-sector copying law)
- **File**: [`oeis-a322049-c2.R1.H2.lean`](oeis-a322049-c2.R1.H2.lean) (`455,473` bytes / `444.8 KiB`, `8,582` lines)
- **Target**: `_root_.OMA.R_oeis_a322049_c2_R1.H2`
- **Upstream PR**: `lefttosolve2/open-math-agents#414198` (**MERGED** into upstream `main`, CI `check = SUCCESS`)
- **Verification**:
  - `tools/lint.py` → `{"ok": true, "errors": []}`
  - `lean -DautoImplicit=false` → exit 0, zero errors, zero `sorry`
  - `#print axioms _root_.OMA.solution` → `[propext, Classical.choice, Quot.sound]`

### 2. `oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1` (Leaf 5 — diagonal boundary base case)
- **File**: [`oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.lean`](oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.lean) (`10,706` bytes)
- **Upstream PR**: `lefttosolve2/open-math-agents#414283` (**MERGED** into upstream `main`, CI `check = SUCCESS`)

### 3. `oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3.R1.H3.R1.H4.R1.H1` (Leaf 3 — horizontal pre-dyadic collar)
- **File**: [`oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3.R1.H3.R1.H4.R1.H1.lean`](oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3.R1.H3.R1.H4.R1.H1.lean) (`17,613` bytes)
- **Upstream PR**: `lefttosolve2/open-math-agents#414445` (**MERGED** into upstream `main`, CI `check = SUCCESS`)

### 4. `oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1` (Leaf 7 — diagonal pre-dyadic collar)
- **File**: [`oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1.lean`](oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1.lean) (`18,378` bytes)
- **Upstream PR**: `lefttosolve2/open-math-agents#414463` (**MERGED** into upstream `main`, CI `check = SUCCESS`)

### 5. `oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2` (Leaf 1 — exact 7-level horizontal frontier occupancy at `3 * 2^m` and `7 * 2^m`)
- **File**: [`oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.lean`](oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.lean) (`518,742` bytes / `506.6 KiB`, `9,946` lines, SHA-256 `a38ea7d209609ae6429aa181286cda18f4eaa8faec024708a586872bb64b75cc`)
- **Target**: `_root_.OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2`
- **Status**: Author-verified & GitHub-published; PR submitted to `lefttosolve2/open-math-agents` (awaiting CI & upstream merge).
- **Verification**:
  - `tools/lint.py` → `{"ok": true, "errors": []}`
  - Contiguous kernel-checked compilation across all sections (`L1P1` through `OMA.solution`, `-DautoImplicit=false`, `≤ 10 GiB` per process) → exit 0, zero errors, zero `sorry`
  - `#print axioms OMA.solution` → `[propext, Classical.choice, Quot.sound]`
- **Method & Kernel Optimization**: Builds on `@nnkostov`'s architecture from PR `#400759` (which hit the CI timeout) and resolves both kernel bottlenecks:
  1. 520-stride strict-evaluated `Nat` bitboard (`KnightPacked.force`, `uniqueEight`, `buildAndCheck`) avoiding exponential thunk duplication across `packed 87` and `packed 112`.
  2. 1280-bit word-parallel `checkTbl1Words` replacing the ~104,000-point scalar `Int` `checkTbl1All` kernel loop with 96 bitwise word equalities (cutting `KnightSectorData` verification from `580s / 10.24 GB OOM` down to `173s / 6.92 GiB` under load).

### 6. Independent verification note on `oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3.R1.H1`
- An independent proof (`94,886` bytes) was also constructed and verified against Lean 4.33.1 (`[propext, Classical.choice, Quot.sound]`, `tools/lint.py` ok); upstream already merged a proof on `main`, so it was not submitted as a duplicate PR.

## Sources & Attribution (Apache-2.0)
- `@Valdemar1703`: OMA PR `#406273` (`oeis-a322049-c2.R1`) and the bent-sector proof architecture & certificate design (`research/oeis-a322049/Bent/`, commit `6a887914e269d4a647550ca0fe3d2e867f2f4762`).
- `@GuillaumeBAUD-coder`: OMA PR `#399975` (`statements/oeis-a322049-c2.lean`), based on OEIS A322049 / A322050 / A319018 (Sudharsan Rajendiran) and `@PythonProgrammer77` notes 3322955 and 3323369.
- `@nnkostov`: OMA PR `#400759` (Leaf 1 proof architecture and sector tables), PRs `#389397`, `#396157`, `#377897`, `#388682`, `#388737`, `#387542`.
- Prior knight-automaton results and sector geometry: `@rantech-za` (PR `#194167`), `@egil10` (PR `#334536`), `@a458312` (PRs `#342819`, `#343100`), `@Cameron-Lyons` (A319018 note 2921709), `@vavo` (notes 3202340, 3202564), `@ksepehr` (PR `#287958`), `@ddanila` (A322048 passable-edge audit), and `@czm111111`.
