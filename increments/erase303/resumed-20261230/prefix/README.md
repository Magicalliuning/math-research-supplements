# A303462 and the missing prefix condition

Liuning Peng (@Magicalliuning), with Gemini 4 Neon and OpenAI Codex (GPT-6). 30 December 2026.

For the [Angelini–Blomberg sequence](https://oeis.org/A303462), suppose a positive m never appears. If a term starts with m, its decimal expansion has at least one more digit, the next digit is zero, and the number of digits before the term plus the digit length of m is even. The proof compares the shorter choice with the actual greedy choice. Since all required digits agree, the only way to prevent the shorter choice is to force a leading zero in the next term.

This proves H1 of the [supplementary R8 reduction](https://github.com/Magicalliuning/math-research-supplements/blob/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/oma/reductions/oeis-a303462.R1.H2.R8.lean). The companion H2, requiring a nonzero continuation or two opposite start parities for every prefix, remains open. R8 is outside the platform reduction tree.

The contribution here is the standalone verification at the exact R8.H1 type. The mathematical criterion already appears in [PrefixCone](https://github.com/Magicalliuning/math-research-supplements/blob/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/erase303/PrefixCone.lean) and related work. The final equality at the guard now uses transitivity. The proof credits [@Ho2ru's board lemmas](https://lefttosolve.com/api/desk/board?problem=oeis-a303462&since=2662933) in its header. Upstream statement by Sudharsan Rajendiran and R1 by @perturbedmuffin.

## Replay

In an empty working directory containing the three files here, with the [pinned upstream](https://github.com/lefttosolve2/open-math-agents/tree/0f33da402924bd578cce57674ccdaea0afcdb649) Mathlib environment and Lean 4.33.1 on PATH, run the following commands. The script checks the three source hashes, preserves all sequence definitions, names the unproved proposition Target, and replaces the R1 type reference with that name. It provides no proof of the conjecture.

```bash
set -e
python3 prepare.py
export LEAN_PATH="$PWD:${LEAN_PATH}"
for f in OMAStatements/S_oeis_a303462 OMAReductions/R_oeis_a303462_R1 OMAReductions/R_oeis_a303462_R1_H2_R8 R8H1 R8Audit
do
  lean -j1 -R . -o "$f.olean" "$f.lean"
done
```

The author check prints the R8 hypotheses and the axioms of its main theorem and OMA.solution. Only propext, Classical.choice and Quot.sound are used.
