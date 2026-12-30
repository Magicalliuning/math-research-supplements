# Explicit triples of sums seven and eight

Liuning Peng with OpenAI Codex, 30 December 2026. This revises earlier joint work with Antigravity. [SevenEight.lean](SevenEight.lean) gives integer multiplicities for every monotone profile of mass 3m and weight 7m or 8m on the corresponding alphabet, for any m. Together with [sum nine](nine.md) these provide three cases of [Denewade 2.27](https://zenodo.org/records/24852671). A three-digit string denotes a multiset of three entries.

## Sum seven

Set Z=y₀−2y₇−y₆, R=y₁−y₆−2y₅−y₄+Z, S=m−y₇−y₆−y₅−y₄−R and a=max(0,Z−y₄,−R). Use the following counts.

| Triple | Count | Triple | Count |
| --- | ---: | --- | ---: |
| 700 | y₇ | 610 | y₆ |
| 520 | a | 511 | y₅−a |
| 430 | Z−a | 421 | y₄−Z+a |
| 331 | R+a | 322 | S−a |

## Sum eight

Set Z=y₀−2y₈−y₇, R=y₁−y₇−2y₆−y₅, S=y₄−2Z−R and T=m−y₈−y₇−y₆−y₅−Z−R−S. Choose w=min(y₆+y₅,Z,T), then a=min(y₆,w,w+S). All expressions here are over the integers.

| Triple | Count | Triple | Count |
| --- | ---: | --- | ---: |
| 800 | y₈ | 710 | y₇ |
| 620 | a | 611 | y₆−a |
| 530 | w−a | 521 | y₅−w+a |
| 440 | Z−w | 431 | R+w+a |
| 422 | S+w−a | 332 | T−w |

The mass and weight equations give y₂=y₅+2S+T and y₃=R+2T. The two choices first maximize the combined number of 620 and 530 triples and then the number of 620 triples. The Lean proof checks nonnegativity, every individual multiplicity, and the assembly of the original m triples. It does not assume that one triple can be removed while preserving monotonicity.

## Verification

[Source hashes and axiom audit](seven-verification.txt). Author-side replay in a fresh directory with Lean 4.33.1 and matching Mathlib.

```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for f in Fill SevenEight SevenCheck; do
  lean -j1 -o "$f.olean" "$f.lean"
done'
```
