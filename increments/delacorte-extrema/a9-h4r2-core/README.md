# Side-9 Delacorte `H4.R2` Reduction to the 24 Core 7-Pin Frames (Pure-Init Kernel + Upstream Bridge)

Liuning Peng (`@Magicalliuning`), AI-assisted. Apache-2.0.

This package contains a complete, machine-checked Lean 4.33.1 proof extending our `H4.R1` reduction (`a9-h4r1-core`: `H4` → 12 6-pin frames) by one full label layer — pinning label `48` — and reducing the hardest open side-9 corner-frame branch **`H4`** (`60 @ (0,0), 72 @ (8,8), 80 @ (0,8)`, corresponding to `oeis-a261177.R1.H1.R1.H4.R2.H1.R1.H4` under open upstream PR `#402463`) for OEIS A261177 (`a(9) ≤ 298864`) to **24 sharp 7-pin core frames**:

> Any side-9 Delacorte grid with `60 @ (0,0)`, `72 @ (8,8)`, `80 @ (0,8)` whose score exceeds `298864` must satisfy
> - `36 ∈ {(0,1), (1,0)}` (0-indexed seat `∈ {1, 9}`),
> - `30 ∈ {(7,8), (8,7)}` (0-indexed seat `∈ {71, 79}`),
> - `40 ∈ {(7,0), (8,0), (8,1)}` (0-indexed seat `∈ {63, 72, 73}`), and
> - `48 ∈ {(7,0), (8,0), (8,1)} \ {pos(40)}` (so `{40, 48}` occupies two of the three bottom-left corner seats `{63, 72, 73}`).

Out of `78 × 77 × 76 × 75 = 34,234,200` ordered placements of `(36, 30, 40, 48)` inside `H4`, **34,234,176** are eliminated (a **1,426,425×** certified reduction) via `H4R1_Core` (`17` modules) plus **63 new certified pure-Init dual modules** (`46` pure Stage-1 + `17` Stage-1+Stage-2), verified inside the Lean 4.33.1 kernel by `rfl` (zero `sorry`, zero `native_decide`, standard axioms only).

## Architecture

1. **Depends on Pure-Init Core & `H4R1_Core` (`../a9-h4r1-core/src/`)**:
   - Imports `DelacorteCore`, `DelacorteCoreCheck`, `H4R1_Core`, and (for the upstream bridge) `DelacorteBridge9`.
2. **63 Certified `H4R2_*.lean` Dual Modules (`src/H4R2_*.lean`)**:
   - **12 per-frame `48`-restriction Stage-1 certificates** (`H4R2_r48_*`): confine `48` to small candidate sets in each of the 12 `H4.R1` core frames.
   - **32 individual off-core `48`-seat elimination certificates** (`H4R2_k48_*`): 26 pure Stage-1 + 6 Stage-1+Stage-2, eliminating every off-core candidate seat of `48` (`∈ {1, 7, 9, 54, 71, 79}`).
   - **19 split-subtree certificates for the two tightest off-core seats** (`H4R2_A_*` for `(36=1, 30=71, 40=72, 48=9)` and `H4R2_B_*` for `(36=1, 30=79, 40=72, 48=9)`): splitting on `24` (and `54` / `20`) using 8 pure Stage-1 + 11 Stage-1+Stage-2 dual certificates.
3. **Pure-Init Master Theorem (`src/H4R2_Core.lean`)**:
   - `H4R2_Core.H4_to_24core` combines `H4R1_Core.H4_to_12core` with all 63 `H4R2_*` modules cleanly with zero Mathlib imports (`11.75s`, `822 MB` RSS).
4. **Exact Upstream Definition Bridge (`src/DelacorteBridge9_R2.lean`)**:
   - `DelacorteBridge9.H4R2_to_24core` lifts `H4R2_Core.H4_to_24core` directly to the exact upstream statement `OMA.S_oeis_a261177.val 9` (`4.36s`, `6.74 GB` RSS).

## Scope & Honesty Statement

- This package is a **strictly verified conditional reduction** (`H4` → 24 7-pin core frames), **not** a complete proof of `a(9) = 298864` or of all of OEIS A261177.
- Upstream PR status: the parent reduction `oeis-a261177.R1.H1.R1.H4.R2.H1.R1` is currently open (`#402463`, `check: SUCCESS`, awaiting maintainer merge). This package is published independently in `Magicalliuning/math-research-supplements` and has not yet been submitted as an upstream PR.
- Verified with Lean `4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`), `#print axioms`, and `leanchecker -v`; see [`verification.txt`](verification.txt) and [`replay.sh`](replay.sh).
