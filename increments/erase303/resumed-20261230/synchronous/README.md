# Simultaneous growth of all decimal suffix classes

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 30 December 2026.

Fix a suffix length d, a positive window width k and a lower bound N. Write A(n,r) for the number of values of [A303462](https://oeis.org/A303462) below 10^n congruent to r modulo 10^d, with zero adjoined.

The theorem `Terminal22.simultaneous` gives **one n ≥ max(N,d)** such that

    (10^k − 1) A(n,r) < A(n+k,r)    for every r < 10^d.

This order of quantifiers strengthens the [earlier growth step](https://github.com/Magicalliuning/math-research-supplements/tree/ab981b80bd22150935e89ae29f47e52f0b2f71f7/increments/erase303/resumed-20261230/rate-proof), which could choose separate windows for each residue. Here the only density input is an unrestricted lower bound, obtained using [@Ho2ru's periodic orbit idea](https://lefttosolve.com/api/desk/board?problem=oeis-a303462&since=2663210). The file includes the author's earlier orbit and dictionary lemmas, drawing on the eligibility and divergence arguments credited in the source.

## Counting argument

Let P(s) count prefixes below 10^s of attained values and the empty prefix. A nonzero child forces its parent to have occurred. Thus P(s+1) ≤ P(s)+9 A(s), where A(s) is the unrestricted count. A polynomial lower bound on P supplies a near-maximal growth window for P of width d+k+1. With h = d+k this yields

    10^h P(s) < A(s+h) + P(s).

Each prefix has at most 10^h possible terminal blocks. Exactly 10^k of them are reserved for any fixed r. The outside classes account for at most (10^h−10^k) P(s) values in total. Set n=s+d and use A(n,r) ≤ P(s). The window is selected before r.

The final theorem proves the H1 type in [the proposed reduction](https://github.com/lefttosolve2/open-math-agents/pull/408340) in a single file. The decrease of the failure proportion in a suitable class remains open. This is an author proof against the specified parent revision.

## Replay

Use the [pinned suffix-rate directory](https://github.com/Magicalliuning/math-research-supplements/tree/e535614f85b8c1f179f63e98bd8dfb5cb31ed464/increments/erase303/resumed-20261230/suffix-rate) and add Synchronized.lean and SyncAudit.lean. Start with an empty output tree and Lean 4.33.1 with Mathlib on LEAN_PATH.

```bash
set -e
python3 prepare.py
cp SuffixRate.lean OMAReductions/R_oeis_a303462_R1_H2_R2_H2_R1_H3_R2.lean
export LEAN_PATH="$PWD:$LEAN_PATH"
for f in OMAStatements/S_oeis_a303462 OMAReductions/R_oeis_a303462_R1 OMAReductions/R_oeis_a303462_R1_H2_R2 OMAReductions/R_oeis_a303462_R1_H2_R2_H2_R1 OMAReductions/R_oeis_a303462_R1_H2_R2_H2_R1_H3_R2 Synchronized SyncAudit
do
  lean -j1 -R . -o "$f.olean" "$f.lean"
done
```

The author rebuilt the seven modules in an empty output tree, including the exact proposed parent. The axiom reports for Terminal22.simultaneous and OMA.solution contain only propext, Classical.choice and Quot.sound. The standalone file passed the local OMA format check. Any platform submission of H1 must await the parent on upstream main.
