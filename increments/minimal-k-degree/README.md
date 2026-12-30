# Minimal K-Degree — `minimal-k-degree.R1.H1`

## Target

- **Upstream step**: `proofs/minimal-k-degree.R1.H1.lean` (`OMA.R_minimal_k_degree_R1.H1`)
- **Upstream reduction**: [`reductions/minimal-k-degree.R1.lean`](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/minimal-k-degree.R1.lean) (statement by `@huynd2210`, source: `https://arxiv.org/abs/2611.38265`)
- **Statement**: Existence of an optimal prefix-free partial computable decoder (`∃ U : Decoder, Optimal U`).

## Proof Outline

1. **Unary self-delimiting header (`parseHeader`)**: Maps `1^e 0 ++ p` to `some (e, p)`, primitive recursive via `Primrec.list_rec`, preserving prefix comparability (`parseHeader_prefix`).
2. **Primitive-recursive prefix conflict filter (`hasConflictAt`, `hasEarlierConflict`)**: Using `Nat.Partrec.Code.evaln` and `Nat.pair`, a code `c` on input `p` is accepted at step `t` only when no earlier step `s' < Nat.pair t (encode p)` halts on a prefix-comparable input `p'`.
3. **Universal prefix-free machine (`U := fun u => Nat.rfindOpt (univStep u)`)**:
   - `Partrec U` follows in one line from `Partrec.rfindOpt` and `Primrec₂ univStep`.
   - `PrefixMachine U` holds unconditionally because any two distinct comparable halting inputs for the same code have distinct step-input pairs, so the larger one triggers `hasEarlierConflict`.
   - Simulation of any `PrefixMachine M` with code `code` holds with overhead `encode code + 1` via `Nat.Partrec.Code.exists_code`, `evaln_complete`, `evaln_sound`, and `Nat.pair_lt_pair_left`.
   - Surjectivity (`∀ s, ∃ p, s ∈ U p`) follows by simulating the length-prefixed identity machine `1^{|s|} 0 s ↦ s`.

## Verification (Author-Side)

- Toolchain: Lean `4.33.1` + pure Mathlib (`-DautoImplicit=false`, only imports `Mathlib.Computability.PartrecCode`)
- Zero `sorry`, zero warnings, `#print axioms OMA.solution` = `[propext, Classical.choice, Quot.sound]`, upstream `tools/lint.py` green.
