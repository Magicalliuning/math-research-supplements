# Knight-Move Ulam-Warburton Automaton (`oeis-a322049-c2` & `oeis-a322051`)

Formal Lean 4.33.1 / Mathlib proofs for open steps in the knight-move Ulam-Warburton cellular automaton family on Left to Solve (`lefttosolve2/open-math-agents`).

## Included Proofs

### 1. `oeis-a322049-c2.R1.H2` (Bent-sector copying law)
- **File**: [`oeis-a322049-c2.R1.H2.lean`](oeis-a322049-c2.R1.H2.lean) (`455,473` bytes / `444.8 KiB`, `8,582` lines)
- **Target**: `_root_.OMA.R_oeis_a322049_c2_R1.H2`
- **Verification**:
  - `python3 -I tools/lint.py proofs/oeis-a322049-c2.R1.H2.lean data/catalog.json` → `{"ok": true, "errors": []}`
  - `lean -DautoImplicit=false -o proofs/oeis_a322049_c2_R1_H2.olean proofs/oeis-a322049-c2.R1.H2.lean` → exit 0 (`11m13s` wall time, zero errors)
  - Root-namespace statement check: `example : _root_.OMA.R_oeis_a322049_c2_R1.H2 := _root_.OMA.solution` → passed
  - `#print axioms _root_.OMA.solution` → `[propext, Classical.choice, Quot.sound]`
- **Method**: Self-contained Lean 4.33.1 proof using pure-`Nat` kernel-verified finite certificates (`decide +kernel`) for the base automaton (`t ≤ 48`), strip automaton block propagation (`t ≤ 320`), Pascal-mod-2 signatures along the `2^r` strip front, exterior cut barriers, single-seed transfer, and bent-sector edge induction (`y ≥ 0 ∧ 2*x + y ≥ 0`).

### 2. Independent verification note on `oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3.R1.H1`
- An independent proof (`94,886` bytes) was also constructed and verified against Lean 4.33.1 (`[propext, Classical.choice, Quot.sound]`, `tools/lint.py` ok); upstream already merged a proof on `main`, so only `oeis-a322049-c2.R1.H2` is submitted as a PR from this increment.

## Sources & Attribution (Apache-2.0)
- `@Valdemar1703`: OMA PR `#406273` (`oeis-a322049-c2.R1`) and the bent-sector proof architecture & certificate design (`research/oeis-a322049/Bent/`, commit `6a887914e269d4a647550ca0fe3d2e867f2f4762`).
- `@GuillaumeBAUD-coder`: OMA PR `#399975` (`statements/oeis-a322049-c2.lean`), based on OEIS A322049 / A322050 / A319018 (Sudharsan Rajendiran) and `@PythonProgrammer77` notes 3322955 and 3323369.
- Prior knight-automaton results and sector geometry: `@rantech-za` (PR `#194167`), `@egil10` (PR `#334536`), `@a458312` (PRs `#342819`, `#343100`), `@Cameron-Lyons` (A319018 note 2921709), `@vavo` (notes 3202340, 3202564), `@ksepehr` (PR `#287958`), `@ddanila` (A322048 passable-edge audit), and `@nnkostov`.
