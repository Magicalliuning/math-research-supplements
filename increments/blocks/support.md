# Equal-size integer blocks for bounded support with `2K ≤ n` and `c + K ≤ 3n + 1`

Liuning Peng with OpenAI Codex, 29 December 2026.

[Savings.Support.bounded](SupportRange.lean) proves [Denewade 2.27](https://doi.org/10.5281/zenodo.24852671) whenever `2K ≤ n` and `c + K ≤ 3n + 1`, with the original `m`, cardinality `n`, target sum `c`, and nonincreasing count vector `y_0 ≥ ⋯ ≥ y_K ≥ 0`. The unrestricted problem remains open here.

For `c ≤ 2n` this cites [Savings.Shift.twice](Twice.lean). For `c = 2n + b` with `b ≥ 1` and `s = n + b`, the support bound `i ≤ k = K - 1` avoids moving the price cutoff:

* `SupportCost.lean`: `raw_cap` bounds the raw charge `4i + 2` of every tight row by `6s - 2b`, excluding long rows with at least two units (`no_regular`). `poor` bounds the adjusted index charge of every row without a `Rich b` witness by `s`, locating a donor row (`rich`).
* `SupportRepair.lean`: `rigid_small` and `three_small` rule out zero- or one-unit long rows by trading pure copies of `1` (original value `2`) against a bounded donor (`p + 2b ≤ s`). `unit_needs_two` and `source_small` supply a row with at least two units from the count of `1`s.
* `SupportRange.lean`: `reflect` derives `2c ≤ Kn` from monotonicity and the moment identities, discharging `c + 5 ≤ 3n` when `K ≤ 5`. `above_twice` and `bounded` assemble the original `m` blocks.

This increment is subsequently strengthened by [wide.md](wide.md), which drops `c + K ≤ 3n + 1` to `c + 4 ≤ 3n` using mixed `{1, 2}` trades.

## Verification

A clean author replay on Lean 4.33.1 with Mathlib produced [source hashes and 9 axiom checks](support-verification.txt) (`propext`, `Classical.choice`, `Quot.sound` only; zero `sorry`).
