# Growth windows for every suffix class of A303462

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 30 December 2026. The proof uses earlier work with Gemini 4 Neon and the [local criterion of @Ho2ru](https://lefttosolve.com/api/desk/board?problem=oeis-a303462&since=2662933).

This proves H1 of the [one-class reduction](https://github.com/Magicalliuning/math-research-supplements/tree/e535614f85b8c1f179f63e98bd8dfb5cb31ed464/increments/erase303/resumed-20261230/suffix-rate) in the shared Lean model of [A303462](https://oeis.org/A303462). For each fixed class the [polynomial lower bound](https://github.com/Magicalliuning/math-research-supplements/blob/e535614f85b8c1f179f63e98bd8dfb5cb31ed464/increments/2026-12-30/a303462/ModularDensity.lean) rules out permanent growth by a factor at most 10^k−1 over k widths. Such a bound would make the normalized count decay geometrically. Guarded truncation follows from the [missing-prefix rule](https://github.com/Magicalliuning/math-research-supplements/tree/010c8b3785f46cb6a527556ace0b61fff2993c91/increments/erase303/resumed-20261230/prefix).

Theorem `Terminal22.only_remaining` identifies the unresolved H2 with surjectivity. It asks for a single suffix class per accuracy with eventually small descent-failure proportion. The class may change with the accuracy. No rate is established here.

## Replay

Use a fresh copy of [increments/erase303](https://github.com/Magicalliuning/math-research-supplements/tree/e535614f85b8c1f179f63e98bd8dfb5cb31ed464/increments/erase303), at that pinned revision. Copy these files into that directory. Add ModularDensity.lean and HalfCutWindow.lean from increments/2026-12-30/a303462 and oeis-a303462.R1.H2.R8.lean from increments/2026-12-30/oma/reductions at the same revision. Run the following with Lean 4.33.1 and Mathlib on LEAN_PATH. The two generated modules combine the same statements and parent proofs in the common model to avoid duplicate declarations.

```bash
set -e
python3 prepare.py
python3 resumed-20261230/suffix-rate/prepare.py
cp resumed-20261230/suffix-rate/SuffixRate.lean .
python3 assemble.py
sha256sum -c dependencies.txt
mkdir out
export LEAN_PATH="$PWD/out:$LEAN_PATH"
while read -r digest file
do
  lean -j1 -R . -o "out/${file%.lean}.olean" "$file"
done < dependencies.txt
for f in ConeParent ConeProof LocalParent RateProof
do
  lean -j1 -R . -o "out/$f.olean" "$f.lean"
done
```

The author check rebuilt the last four modules in a fresh directory, using the previously verified dependencies read-only after source hash checks. Printed axiom reports used only propext, Classical.choice and Quot.sound. The auxiliary proof has no standalone submission status.
