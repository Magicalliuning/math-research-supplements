# `oeis-a303462.R1.H2.R2.H2.R3.H1`

Verified pure-Mathlib Lean 4.33.1 proof of `OMA.R_oeis_a303462_R1_H2_R2_H2_R3.H1`: for every `p ≥ 20`,
`(Nat.digits 10 (a (p + 1))).length < (digitStr (fun i => a (i + 1)) p).length`.

## Proof Outline
Let `s = digitStr (fun i => a (i + 1)) p` and `L = s.length ≥ p ≥ 20`. Set `K = (L - 1) / 2 ≥ 9`, so `2^K > 2K + 2 ≥ L ≥ p`.
1. For each `v : Fin K → Bool`, construct a `(L - 1)`-digit word `w v` whose entry at offset `t` is `s.getD ((L + t) / 2) 0` whenever `L + t` is even, and `if v ⟨t / 2, _⟩ then 2 else 1` whenever `L + t` is odd.
2. Then `s ++ w v` is `SelfSimilar`, has odd length `2L - 1` (so `next (s ++ w v) = 1 ≠ 0`), and `w v` has nonzero leading digit (from `next s ≠ 0` when `L` is even, and `{1, 2}` when `L` is odd).
3. Encoding `w v` as `m v = Nat.ofDigits 10 (w v).reverse` gives `2^K > p` distinct extendable candidates of length `L - 1`. By pigeonhole, some `m v ∉ terms p`, so greed forces `a (p + 1) ≤ m v`, hence `(Nat.digits 10 (a (p + 1))).length ≤ L - 1 < L`.

## Verification
- Compiled with Lean 4.33.1 (`lean -DautoImplicit=false`), zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`.
- `#print axioms OMA.solution`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and full catalog `tools/lint.py ... data/catalog.json`: `{"ok": true, "errors": []}`.
