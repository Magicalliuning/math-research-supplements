# Locality in the gap index for arbitrary real price lists

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the mathematics, proof and verification. This is a dual use of the kernel rank argument of [Li and Wang](https://zenodo.org/records/25472047), Lemma 1, using our earlier formalizations [Directions.lean](../../Directions.lean) and [Rank.lean](../../Rank.lean). Compare [trureturing's sharp six-level theorem](https://the-omega-institute.github.io/trureturing-mdbook/Problems/wang-chen-song-2026-appt-extreme-six-levels.html). No priority claim for the bound on extreme spectra is made.

[ListWidth.lean](ListWidth.lean) concerns any real eight-entry list b, on any set S of allowed spectral gaps. Its admissibility is equivalent to admissibility on every subset T of S satisfying either of the following conditions, with positions numbered from one.

* T has at most three elements.
* T contains position six and has at most five elements.

In particular, tests on at most five positions suffice for arbitrary S, and at most three suffice if the sixth position is absent. Each smaller set can be checked with a different certificate. The [exact dual](../list-dual/README.md) then yields one common certificate on S. The statement does not allow choosing independent certificates for individual positions.

The proof retains the same b. At a failing spectrum, choose the sign of a kernel-preserving line so that the excess bill cannot decrease. Pass to an endpoint retaining every old tie and decreasing the dimension of the direction space. The rigid endpoint still fails. Counting its positive gaps by the rank budget gives the asserted subfamily. If its first eight entries are equal, only the final gap is possible.

Admissibility for all physical witnesses on these smaller sets remains a separate question. Use a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and dependencies on LEAN_PATH. Run `bash replay.sh` here. See [verification.txt](verification.txt).
