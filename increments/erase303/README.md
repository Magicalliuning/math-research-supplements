# Arbitrary suffixes on the greedy orbit of A303462

Liuning Peng (Magicalliuning), 29 December 2026. OpenAI Codex (GPT-6) developed the argument and Lean code with the author's direction. This is an author-side Lean check. No independent review or priority claim is implied.

For every finite decimal string, including strings with leading zeros, arbitrarily late **single terms** of [OEIS A303462](https://oeis.org/A303462) end with that string. See `Suffix303.every_suffix`. The permutation question [R1.H2](https://lefttosolve.com/p/oeis-a303462.R1.H2) remains open here. A long left context can remain before any prescribed suffix.

## Argument

Use zero-based digit indices and let L be the total length before the current term. Its even absolute positions copy consecutive digits of the earlier tape. The one-step extension construction gives an upper bound of L+1 digits for the chosen term. Truncating strictly before its end to an odd absolute endpoint therefore leaves all forced digits available in the old tape.

In `lift` we keep the forced digits and prescribe arbitrary free digits over a block inside the term, starting at an odd position and ending at an even one. We choose a legal leading digit. The resulting shorter number fits and is strictly smaller, so greed forces it into the **earlier** inventory. The block is now a suffix. Its earlier occurrence can have either start parity.

The lemma `grids` constructs arbitrarily late repetitions of any finite pattern at a spacing fixed by its length. Induct on the length, prescribing the odd relative offsets on a grid at half scale. Take two distant copies of that grid. Term lengths tend to infinity, so one copy has room on both sides inside a projected chunk. Lift that copy and fill the remaining offsets. The grid spacing doubles. The left margin makes the resulting location arbitrarily late. One more lift with a prescribed ending gives the suffix theorem. This proof needs no normality estimate.

## Sources and verification

The statement by Sudharsan Rajendiran, [R1](https://github.com/lefttosolve2/open-math-agents/pull/146663) by @perturbedmuffin and [H1](https://github.com/lefttosolve2/open-math-agents/pull/196406) come from [this revision](https://github.com/lefttosolve2/open-math-agents/tree/8801a801e62d83169d87051b9b64e03da7dc8434). H1 credits @RGerhardt-Pressmind. The [board notes by @Ho2ru](https://lefttosolve.com/api/desk/board?problem=oeis-a303462&since=2662933) numbered 2662934, 2662943, 2662947, 2662958, 2662963, 2663208 and 2663211 supply the local criterion and projection lemmas. The bound in `cap` extracts the length in that construction. The new work starts with the suffix lift. The grid conclusion alone is also implied by the informal normality argument on that board.

Run in a fresh copy with Lean 4.33.1, Mathlib and its dependencies on LEAN_PATH. The preparation script downloads the public dependencies, concatenates their modules, changes the conjecture declaration to its proposition, adjusts names and checks the generated file's SHA-256 before writing it. The conjecture supplies no proof.

```sh
python3 prepare.py
mkdir out
export LEAN_PATH="$PWD/out:$LEAN_PATH"
for f in Prior Lift Suffix; do
  lean -j1 -R . -o "out/$f.olean" "$f.lean" || exit 1
done
```

The clean build reported only `propext`, `Classical.choice` and `Quot.sound` for `lift`, `grids` and `every_suffix`.

## Reduction to changing one leading digit

Write a term as x = b·10^k + r, with b a single nonzero digit and 0 < r < 10^k. Consider the following local requirement. Some term y < x has the same remainder r modulo 10^k. Its index may be later. It may simply have a smaller leading digit, and it need not equal r.

In `Residue.lean`, every residue modulo every power of ten occurs arbitrarily late. Given a positive m, take d with m < 10^d. Choose the **least value** among all terms congruent to m modulo 10^d. If it is at least 10^d, the local requirement decreases it at a scale k ≥ d, preserving its residue modulo 10^d. This contradicts minimality. The converse uses y = r. Thus the requirement is equivalent to R1.H2 on the actual orbit.

The two conditions are separate even for infinite sets. All positive integers above nine meet every residue class but fail the local requirement at 11. The powers of ten meet the requirement vacuously and miss residue 2 modulo 10. The local requirement remains unproved for A303462.

Continue the commands above with `Residue` and `Connect` in that order. The latter contains the reduction and its application to the unconditional suffix theorem, with the same three axioms. `Descent.lean` is the standalone version of the reduction for the Open Math Agents parent module. It was also compiled separately with the same audit.
