# Changing the residue class at each width

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6). 30 December 2026.

The [A303462](https://oeis.org/A303462) values counted below belong to the entire greedy image, with zero adjoined. Write A(t,q,r) for their count below 10^t in residue r modulo q. Write F(t,q,r) for the count among them with no smaller representative after deleting one leading digit, restricted to nonzero remainders. The [earlier test](https://github.com/Magicalliuning/math-research-supplements/tree/ab981b80bd22150935e89ae29f47e52f0b2f71f7/increments/erase303/resumed-20261230/suffix-rate) fixes a decimal suffix once per precision. The following two equivalent tests allow q and r to change at each width.

* **Growing moduli.** For every C > 0, at all sufficiently large t, some q and r with 0 ≤ r < q and q (floor(log₁₀ t)+3)³ ≤ t satisfy C F(t,q,r) ≤ A(t,q,r).
* **Sparse widths.** Set S = (h+2)³ 10^h. Test widths t = n+h+1 for 0 ≤ n below the largest power of two at most S. Allow all q ≤ 10^h. For every C and B, at some h, more than B (h+2)² 10^h widths must have a passing class. Thus a fraction tending to zero can suffice.

Both tests are open. In particular the first does not follow just from a lower bound on A.

## Proof

Use the [prior complete-root bounds](https://github.com/Magicalliuning/math-research-supplements/blob/ab981b80bd22150935e89ae29f47e52f0b2f71f7/increments/erase303/Scale.lean). At width n there is a dictionary of possible prefixes, including zero. For q ≤ 10^h, put a = floor(10^h/q). Every prefix contributes at most 20a values to any class after h+1 digits. Each complete stuck root contributes at least 8a attained failures to **each** class, by selecting a suitable offset in the guarded interval. The factors a cancel. In a counterexample the number of widths with too few complete roots is uniformly bounded by a constant depending only on the omitted number times (h+2)² 10^h. No union bound over q or r is needed.

## Verification

Copy both files into a fresh copy of the [parent directory](https://github.com/Magicalliuning/math-research-supplements/tree/ab981b80bd22150935e89ae29f47e52f0b2f71f7/increments/erase303). Follow the parent source credits, including [@Ho2ru's notes](https://lefttosolve.com/api/desk/board?problem=oeis-a303462&since=2662933). Use Lean 4.33.1 with Mathlib on LEAN_PATH.

```bash
set -e
python3 prepare.py
python3 prepare_window.py
mkdir out
export LEAN_PATH="$PWD/out:$LEAN_PATH"
for f in Prior Lift Suffix Growth Marker Near Rows Trim Least Stable Powers Size High WindowHelper Average PrefixCounts LogWindows Propagation Descendants Thick Scale MovingClasses SparseWidths
do
  lean -j1 -R . -o "out/$f.olean" "$f.lean"
done
```

The new modules were checked in an empty output tree with earlier verified dependencies read-only after source hash checks. Both equivalences and the obstruction bounds use only propext, Classical.choice and Quot.sound. This is author verification.
