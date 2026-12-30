# Two further checks on the A303462 orbit

Liuning Peng (@Magicalliuning), with Gemini 4 Neon and OpenAI Codex (GPT-6). 30 December 2026. These files complete two earlier drafts by the same project on the [Angelini–Blomberg sequence](https://oeis.org/A303462).

## Prefixes

If a positive m is missing, each attained extension by t ≥ 1 digits belongs to the zero subinterval. Hence at most 10^(t−1) of the 10^t candidates in that interval are attained. The parity of the cut and the projected zero digit are both pinned. If 10m occurs, the next cut is odd and no earlier term had decimal prefix m. The final half-window obstruction applies to **any** omitted m, despite its name referring to the least such m.

The zero-extension restriction also appears in the [standalone R8.H1 check](https://github.com/Magicalliuning/math-research-supplements/tree/010c8b3785f46cb6a527556ace0b61fff2993c91/increments/erase303/resumed-20261230/prefix). The proof combines previous prefix and half-window results. No priority claim or solution of the remaining step is intended.

## Digit statistics

The third and fourth moments about 9/2 tend to zero and 9669/80 respectively. The file also bounds the proportion of sliding windows whose mean differs from 9/2 by at least a given positive tolerance, and gives explicit bounds for Pearson divergence and the maximum individual block-frequency error. The window estimates average over all starting positions. They do not give the needed recurrence at projected term boundaries.

## Replay

Start from [the pinned revision](https://github.com/Magicalliuning/math-research-supplements/tree/32d6c2e6ea59f1684db573b3cf62d6473bf2464d/increments/erase303). The sequence, local criterion, and prior results have the credits recorded there, including [@Ho2ru's notes](https://lefttosolve.com/api/desk/board?problem=oeis-a303462&since=2662933). Put these two Lean files and dependencies.txt into a fresh copy of increments/erase303. Copy the missing Lean sources listed in dependencies.txt from increments/2026-12-30/a303462 of the same revision. Use Lean 4.33.1 with the Mathlib environment on LEAN_PATH.

```bash
set -e
python3 prepare.py
sha256sum -c dependencies.txt
mkdir out
export LEAN_PATH="$PWD/out:$LEAN_PATH"
while read -r digest file
do
  lean -j1 -R . -o "out/${file%.lean}.olean" "$file"
done < dependencies.txt
for f in BenfordConeRigidity DigitCumulants
do
  lean -j1 -R . -o "out/$f.olean" "$f.lean"
done
```

The replay checked 22 upstream source hashes through HalfCutWindow against the previously verified dependencies and rebuilt the next 20 modules, starting with the published version of ParityCounts. The two new modules were compiled afresh against that tree. The prefix proof uses same_word_index and the current filter-cardinality identity. All 14 printed theorem checks use only propext, Classical.choice and Quot.sound.
