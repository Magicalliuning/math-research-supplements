# Universal `∀ n` Discrete-Calculus, Pairwise Swap & Sorted Rearrangement Theorems for OEIS A261177

Liuning Peng (`@Magicalliuning`), AI-assisted. Apache-2.0.

Directly in the exact upstream `OMA.S_oeis_a261177.val n` / `OMA.S_oeis_a261177.a n` definition (no auxiliary redefinition), `DelacorteExtremal.lean` proves five universal (`∀ n : ℕ`) extremal and discrete-calculus theorems in Lean 4.33.1 with zero `sorry`, zero `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only:

1. **`four_val_swap_sub`** (*Exact Discrete Gradient / Pairwise Swap Identity, `∀ n`*):
   Closed-form formula for `4 * (val n (swap a b) - val n q)` separating the radial-energy exchange `(W(n², a+1) - W(n², b+1)) * (R(q b) - R(q a))` from the two divisor-band centroid-shift sums over `{d ∈ [1, n²/2] : d ∣ a+1, d ∤ b+1}` and `{d ∈ [1, n²/2] : d ∣ b+1, d ∤ a+1}`.
2. **`four_val_swap_of_dvd`** (*One-Sided Divisibility Swap Formula, `∀ n`*):
   Whenever `(a + 1) ∣ (b + 1)`, the `{d ∣ a+1, d ∤ b+1}` divisor sum vanishes identically.
3. **`val_swap_eq_of_same_small_divisors`** (*Small-Divisor Invariance Corollary, `∀ n`*):
   Any two labels sharing the same divisors in `[1, ⌊n²/2⌋]` can be swapped without changing `val n`.
4. **`four_val_le_radial_sub_even_parity`** (*Universal Even-`n` Centroid-Parity-Tightened Radial Bound, `∀ n`*):
   For every even `n : ℕ` and every grid bijection `q`, every divisor `d ∈ [1, ⌊n²/2⌋]` with odd multiplicity `⌊n²/d⌋` has odd X- and Y-centroids (`Sx(d)² + Sy(d)² ≥ 2`), giving an unconditional `2 * ∑_{odd mult} φ(d)` improvement over the pure radial upper bound.
5. **`four_a_le_rearrangement_sub_even_parity`** (*Universal Hardy–Littlewood–Pólya Sorted Rearrangement Bound on `a(n)`, `∀ n`*):
   Proves the adjacent-inversion finite rearrangement inequality `rearrangement_fin` and combines it with `four_val_le_radial_sub_even_parity` to obtain a closed-form universal upper bound on `4 * OMA.S_oeis_a261177.a n` for every `n : ℕ`.

## Scope & Honesty Statement

- This package proves universal (`∀ n : ℕ`) structural and upper-bound theorems for OEIS A261177; it does **not** settle the open exact maxima `a(8)..a(13)` on its own.
- Verified with Lean `4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`), `#print axioms`, and `leanchecker -v`; see [`verification.txt`](verification.txt) and [`replay.sh`](replay.sh).
