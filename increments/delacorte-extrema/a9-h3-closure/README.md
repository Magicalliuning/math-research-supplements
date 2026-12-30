# Side-9 Delacorte `H3` Terminal 12-Case Closure (`Close_H1` and `Close_H2`)

Liuning Peng (`@Magicalliuning`), AI-assisted. Apache-2.0.

This package contains the complete Lean 4.33.1 proof closing the 12 terminal 8-pin subcases of the side-9 corner-frame branch **`H3`** (`60 @ (0,0), 72 @ (0,8)`, `80 ∈ {(0,1), (1,0)}`, corresponding to the two terminal steps under `oeis-a261177.R1.H1.R1.H4.R2.H1.R1.H3`) for OEIS A261177 (`a(9) ≤ 298864`):

- **`Close_H1.lean`**: proves `score q ≤ 298864` for all 6 terminal cases under `60 @ (0,0), 72 @ (0,8), 80 @ (0,1), 36 @ (8,0), 24 ∈ {(2,0),(6,0)}, (30,40,48) ∈ {(7,8),(8,7),(8,8)}` (matching verbatim `H1` of `oeis-a261177.R1.H1.R1.H4.R2.H1.R1.H3.R1.H1.R1`).
- **`Close_H2.lean`**: proves `score q ≤ 298864` for all 6 terminal cases under `60 @ (0,0), 72 @ (0,8), 80 @ (1,0), 36 @ (8,0), 24 ∈ {(2,0),(6,0)}, (30,40,48) ∈ {(7,8),(8,7),(8,8)}` (matching verbatim `H1` of `oeis-a261177.R1.H1.R1.H4.R2.H1.R1.H3.R1.H2.R1`).

## Structure

- `src/Base9.lean`: exact side-9 ledger + Stage-1 / Stage-2 dual soundness framework bridged directly to `OMA.S_oeis_a261177.val 9`.
- `src/Cert_H1_c{0..5}_S{1,2}.lean` (12 modules) + `src/Close_H1.lean`: 6 Stage-1 + Stage-2 paired certificates closing all 6 terminal cases of `H3.H1`.
- `src/Cert_H2_c{0..5}_S{1,2}.lean` (12 modules) + `src/Close_H2.lean`: 6 Stage-1 + Stage-2 paired certificates closing all 6 terminal cases of `H3.H2`.

## Scope & Honesty Statement

- These 27 modules prove the **12 terminal 8-pin cases of branch `H3`** directly against `OMA.S_oeis_a261177.val 9`. Together with the parent `H3` reduction chain (pending upstream merge of open PR `#402463`), they close branch `H3`, **not** all of `a(9) = 298864` (branch `H4` remains reduced to 12 6-pin core frames in [`../a9-h4r1-core`](../a9-h4r1-core)).
- Verified with Lean `4.33.1`, `#print axioms` (`[propext, Classical.choice, Quot.sound]` only; zero `sorry`, zero `native_decide`, zero custom axioms), and `leanchecker -v` (`Base9`, `Close_H1`, `Close_H2`); see [`verification.txt`](verification.txt) and [`replay.sh`](replay.sh).
