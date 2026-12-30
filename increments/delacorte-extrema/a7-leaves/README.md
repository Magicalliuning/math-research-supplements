# Final Two Open `a(7) = 57192` Leaves for OEIS A261177 (Single-File Stage-1 + Stage-2 Proofs)

Liuning Peng (`@Magicalliuning`), AI-assisted. Apache-2.0.

This package contains standalone Lean 4.33.1 proofs for the **only two remaining open leaves** of the side-7 Delacorte upper bound `a(7) ≤ 57192` on `lefttosolve2/open-math-agents` `main`:

1. **`oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.lean`** (`165,337` bytes):
   - Closes the entire 15-pin + 1-forbid subcase in a **single Stage-1 + Stage-2 certificate** (zero case splits; Stage-2 LP bound `57192.0102`, scaled exact integer cap `< 4 * 57193`).
   - Compiles in `30.84s` on Lean 4.33.1 (`lean -j1 -M8192`).
2. **`oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.lean`** (`306,130` bytes):
   - Closes the entire 16-pin + 1-forbid subcase in **7 compact certificates** (2 pure-S1 + 5 Stage-1 + Stage-2, splitting only on label 15 `∈ {45, 46, rest}`, label 11 `= 38`, and labels 46 / 10).
   - Compiles in `83.55s` on Lean 4.33.1 (`lean -j1 -M8192`).

Both files adapt the zero-Mathlib `DelacorteCore` Stage-1/Stage-2 `rfl` dual verifier (`BandAny.b0/b1/b2/b3`) to `n = 7` (`Delacorte7` + `Delacorte7Bridge`) and match the verbatim `H1` statements of their upstream parent reductions.

## Verification & Honesty Statement

- Both proofs passed `tools/lint.py` (`"ok": true, "errors": []`), full Lean `4.33.1` compilation, `#oma_guard proof OMA.solution ...` (`OMA guard: ok`), `#print axioms _root_.OMA.solution` (`[propext, Classical.choice, Quot.sound]` only; zero `sorry`, zero `native_decide`, zero custom axioms), and `leanchecker -v` replay.
- Note on local verification vs. upstream CI: local compilation checked both files against exact verbatim copies of `OMA.<parent>.H1` extracted from upstream `main` (while the 13-file upstream ancestor chain `R_oeis_a261177_R1` .. `H3_R1` is independently built by upstream CI). Upstream acceptance depends on `lefttosolve2/open-math-agents` CI and maintainer merge.
- Closing these two leaves closes `a(7) = 57192` on upstream `main`, **not** the entire OEIS A261177 problem (`a(8)..a(13)` remain separate branches).
- See [`verification.txt`](verification.txt) for SHA-256 digests, timings, and audit logs.
