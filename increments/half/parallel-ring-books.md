# Universal 2-terminal composition obstructions: parallel books, necklaces / rings of blocks, and `l`-fold edge subdivisions

Liuning Peng (Magicalliuning), with Antigravity/Gemini assistance. Research increment 48, 29 December 2026 (UTC+8).

This establishes universal, exception-free counting formulas and 2-adic / Diophantine obstructions for the fundamental 2-terminal graph composition operations in [Philip Weiss's problem](https://mathoverflow.net/questions/516850): `k`-fold parallel books `H^{∥k}`, spined parallel books `H^{∥k} + 01`, general 2-terminal edge substitution `G[H]`, necklaces / rings of blocks `C_k[H]`, and `l`-fold edge subdivisions `G[P_{l+1}]`. **The full unbounded-order conjecture remains open.**

## What is proved

One new standalone Lean 4.33.1 module ([ParallelAndRingBooks.lean](ParallelAndRingBooks.lean)), depending **only** on [Core.lean](Core.lean), proves 16 public theorems:

1. **Parallel books `H^{∥k}` and spined parallel books `H^{∥k} + 01`** (`parallelPower_edgeSet_ncard`, `spinedParallelPower_edgeSet_ncard`, `parallelPower_connectingCount`, `spinedParallelPower_connectingCount`, `parallelPower_not_half`, `parallelPower_two_half_iff`, `spinedParallelPower_not_half`):
   - Exact formulas `C(H^{∥k}) + B(H)^k = Y(H)^k` and `C(H^{∥k} + 01) + B(H)^k = 2 * Y(H)^k` for every 2-terminal graph `H : SimpleGraph (Fin (r + 2))` with `¬ H.Adj 0 1`.
   - For **every** `r ≥ 1`, **every** `H` with `¬ H.Adj 0 1`, and **every** `k ≥ 3`, `¬ IsHalfConnected (parallelPower H k)`.
   - Exact `k = 2` classification: `IsHalfConnected (parallelPower H 2) ↔ 4 * Y(H) = 3 * 2^|E(H)| ∧ 4 * B(H) = 2^|E(H)|`.
   - For **every** `r ≥ 1`, **every** `H` with `¬ H.Adj 0 1`, and **every** `k ≥ 2`, `¬ IsHalfConnected (spinedParallelPower H k)`.
2. **General 2-terminal edge substitution `G[H]`** (`edgeSub_edgeSet_ncard`, `edgeSub_connectingCount`, `edgeSub_odd_not_half`, `edgeSub_low_touch_not_half`):
   - Exact edge count `|E(G[H])| = |E(G)| * |E(H)|` and exact reliability-polynomial sum `C(G[H]) = ∑_{F ≤ G, F.Connected} C(H)^|E(F)| * B(H)^(|E(G)| - |E(F)|)` for **every** host `G : SimpleGraph (Fin N)` and **every** 2-terminal block `H : SimpleGraph (Fin (r + 2))` (whether or not `H.Adj 0 1`).
   - Universal parity exclusion (`Odd C(H) ∧ Even B(H) ⇒ ¬ IsHalfConnected (G[H])`) and low-touching reliability exclusion (`2 * (C(H) + B(H)) ≤ 2^|E(H)| ∧ |E(G)| ≥ 2 ⇒ ¬ IsHalfConnected (G[H])`).
3. **Universal necklace / ring-of-blocks theorem** (`ringOfBlocks_connectingCount`, `ringOfBlocks_half_iff`, `cycleGraph_half_iff`):
   - Exact formula `C(C_k[H]) = C(H)^(k - 1) * (C(H) + k * B(H))` for all `k ≥ 3`.
   - Exact classification: for **every** `k ≥ 3`, `r : ℕ`, and `H : SimpleGraph (Fin (r + 2))`,
     `IsHalfConnected (edgeSub (cycleGraph k) H) ↔ k = 3 ∧ r = 0 ∧ H.Adj (term0 r) (term1 r)`
     (so `K_3` is the unique half-connected ring of blocks); in particular `IsHalfConnected (cycleGraph k) ↔ k = 3`.
4. **Universal `l`-fold edge subdivision exclusion** (`subdivision_connectingCount`, `subdivision_not_half`):
   - Exact formula `C(G[P_{l+1}]) = ∑_{F ≤ G, F.Connected} l^(|E(G)| - |E(F)|)`.
   - For **every** `N ≥ 2`, **every** graph `G : SimpleGraph (Fin N)`, and **every** subdivision length `l ≥ 2`, `¬ IsHalfConnected (edgeSub G (pathBlock l))`.

## Verification

Author-side clean replay of `Core.lean` and `ParallelAndRingBooks.lean` from an empty output directory on `k3s-compute` (`VM-203`) with Lean 4.33.1 (`-DautoImplicit=false -DwarningAsError=true`) passed in 34s with exit code 0, zero warnings, zero `sorry`, zero `native_decide`, all 16 checked public theorems depending only on `[propext, Classical.choice, Quot.sound]` (`custom_axiom_decls=0`), and `rfl` definitional compatibility against the OMA statement (`connectingCount`, `IsHalfConnected`); see [parallel-ring-books-verification.txt](parallel-ring-books-verification.txt). No independent review or upstream merge is claimed.
