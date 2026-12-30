# One suffix class at each accuracy for A303462

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 30 December 2026.

This is a reduction of [the vanishing failure proportion step](https://lefttosolve.com/p/oeis-a303462.R1.H2.R2.H2.R1.H3) for the [greedy sequence of Angelini and Blomberg](https://oeis.org/A303462). The [parent](https://github.com/lefttosolve2/open-math-agents/pull/403565) asks about all attained values. As in the author's earlier [Bands](https://github.com/Magicalliuning/math-research-supplements/blob/010c8b3785f46cb6a527556ace0b61fff2993c91/increments/erase303/Bands.lean) argument, count by value, with zero included.

Fix a decimal suffix of length d ≥ 1 and allow leading zeros. Let A(n) count attained values below 10ⁿ in this class. Count a failure at an attained x of e+1 digits when x modulo 10ᵉ is nonzero and no smaller attained value has the same remainder. Write F(n) for the number of these failures in the class below 10ⁿ. Only smaller values matter, including ones occurring later in time.

* H1 asks for arbitrarily late growth windows with A(n+k) > (10ᵏ−1)A(n) in each class and a guarded prefix truncation property.
* H2 asks that for each C > 0 there be a single suffix class with C F(n) ≤ A(n) for every sufficiently large n. Both the class and its length may vary with C. This is open.

To prove the implication, choose k with 10m+10 ≤ 10ᵏ for a putative omission m. At every window from H1 with n ≥ d, the quotient by 10ⁿ avoids 10m+1 through 10m+9. Each new remainder absent from A(n) has a least attained representative. That representative fails descent and still lies in the chosen class. The resulting bound A(n+k) ≤ (10ᵏ−9)(A(n)+F(n+k)) contradicts H2 with C = 10^(2k). This proves coverage and hence the requested parent implication. The proof needs no uniform rate over all classes.

## Replay

With Lean 4.33.1 and Mathlib on LEAN_PATH run in a clean directory with these files. The preparation script pins upstream at [0f33da4](https://github.com/lefttosolve2/open-math-agents/tree/0f33da402924bd578cce57674ccdaea0afcdb649), checks source hashes, and names the original unproved proposition Target. It supplies no proof of that proposition. The sequence definitions are unchanged.

```bash
set -e
python3 prepare.py
export LEAN_PATH="$PWD:$LEAN_PATH"
for f in OMAStatements/S_oeis_a303462 OMAReductions/R_oeis_a303462_R1 OMAReductions/R_oeis_a303462_R1_H2_R2 OMAReductions/R_oeis_a303462_R1_H2_R2_H2_R1 SuffixRate RateAudit
do
  lean -j1 -R . -o "$f.olean" "$f.lean"
done
```

The clean author check of the reduction and coverage implication used only propext, Classical.choice and Quot.sound. The standalone reduction contains no step proof.
