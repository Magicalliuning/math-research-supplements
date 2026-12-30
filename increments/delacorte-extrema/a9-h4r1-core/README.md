# Side-9 Delacorte `H4.R1` Reduction to the 12 Core 6-Pin Frames (Pure-Init Kernel + Upstream Bridge)

Liuning Peng (`@Magicalliuning`), AI-assisted. Apache-2.0.

This package contains a complete, machine-checked Lean 4.33.1 proof reducing the hardest open side-9 corner-frame branch **`H4`** (`60 @ (0,0), 72 @ (8,8), 80 @ (0,8)`, corresponding to `oeis-a261177.R1.H1.R1.H4.R2.H1.R1.H4` under open upstream PR `#402463`) for OEIS A261177 (`a(9) ≤ 298864`) to **12 sharp 6-pin core frames**:

> Any side-9 Delacorte grid with `60 @ (0,0)`, `72 @ (8,8)`, `80 @ (0,8)` whose score exceeds `298864` must satisfy
> - `36 ∈ {(0,1), (1,0)}` (0-indexed seat `∈ {1, 9}`),
> - `30 ∈ {(7,8), (8,7)}` (0-indexed seat `∈ {71, 79}`), and
> - `40 ∈ {(7,0), (8,0), (8,1)}` (0-indexed seat `∈ {63, 72, 73}`).

Out of `78 × 77 × 76 = 456,456` unordered placements of `(36, 30, 40)` inside `H4`, **456,444** are eliminated by 17 certified Stage-1 and Stage-1+Stage-2 dual certificates verified inside the Lean 4.33.1 kernel by `rfl` (zero `sorry`, zero `native_decide`, standard axioms only).

## Architecture

1. **Zero-Mathlib Pure-Init Dual Verifier (`src/DelacorteCore.lean`, `src/DelacorteCoreCheck.lean`)**:
   - Formalizes exact `ScoreLHS` (`4 × val 9`), Stage-1 separable axis-band LP duals (`checkS1` / `kill_by_S1`), and Stage-2 domain-pruned coupled 2D band duals (`BandAny.b0` all-pinned, `b1` separable, `b2` 2-free exact, `b3` 3-free exact; `checkS2` / `kill_by_S1S2`).
   - Compiles in `~3.8s` (`< 700 MB` RSS) without importing Mathlib, making `rfl` certificate replay fast and modular.
2. **17 Certified Dual Modules (`src/H4R1_*.lean`)**:
   - **5 pure-S1 certificates**: `H4R1_c36` (`36 ∉ {1,9}`), `H4R1_c30` (`30 ∉ {62,71,78,79}`), `H4R1_c40a` (`40 ∉ {63,72,73,74}`), `H4R1_c40b_1` (`40=74, 36=1, 30 ∈ {62,71,78,79}`), `H4R1_k_1_78_63`.
   - **12 Stage-1 + Stage-2 certificates**: `H4R1_c40b_9` (`40=74, 36=9, 30 ∈ {62,71,78,79}`) and the 11 remaining non-core triples `(36, 30, 40) ∈ {1,9} × {62,78} × {63,72,73} \ {(1,78,63)}`.
3. **Pure-Init Master Theorem (`src/H4R1_Core.lean`)**:
   - `H4R1_Core.H4_to_12core` combines all 17 modules cleanly with zero Mathlib imports (`1.65s`, `592 MB` RSS).
4. **Exact Upstream Definition Bridge (`src/DelacorteBridge9.lean`)**:
   - Proves `DelacorteBridge9.four_val_eq_scoreLHS` (exact identity `4 * OMA.S_oeis_a261177.val 9 ... = DelacorteCore.scoreLHS ...`) and `DelacorteBridge9.H4R1_to_12core` directly in the upstream `OMA.S_oeis_a261177.val 9` signature.

## Scope & Honesty Statement

- This package is a **strictly verified conditional reduction** (`H4` → 12 6-pin core frames), **not** a complete proof of `a(9) = 298864` or of all of OEIS A261177.
- All 12 surviving core frames have Stage-1 LP upper bounds in `[299049.04, 299095.60]`, confirming sharpness of this reduction level.
- Upstream PR status: the parent reduction `oeis-a261177.R1.H1.R1.H4.R2.H1.R1` is currently open (`#402463`, `check: SUCCESS`, awaiting maintainer merge). This package is published independently in `Magicalliuning/math-research-supplements` and has not yet been submitted as an upstream PR.
- Verified with Lean `4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`), `#print axioms`, and `leanchecker -v`; see [`verification.txt`](verification.txt) and [`replay.sh`](replay.sh).
