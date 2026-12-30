# All monotone inventories for triples of sum nine

Liuning Peng with OpenAI Codex, 30 December 2026. The multiset assembly routines build on the sum-seven and sum-eight drafts made with Antigravity.

[Nine.solve_L9_n3](Nine.lean) gives m integer triples of sum 9 for every nonincreasing inventory on 0 through 9 of mass 3m and weight 9m. There is no bound on m. Trailing multiplicities may be zero. This is a special case of [Denewade 2.27](https://zenodo.org/records/24852671). The component [Nine.nine_counts](Nine.lean) determines nonnegative integer multiplicities for the twelve possible triple types.

Use a string of three digits for a multiset of three entries. Let Z=y₀−2y₉−y₈, I=y₇, H=y₆, G=y₅, R=y₁−y₈−2I−H, S=y₄−Z−2R and U=m−y₉−y₈−I−H−G−R−S. Take the following three integers in order.

    x = min(U, G, G−Z+H, R+Z, R+I+H)
    w = min(I+H, Z, S+2x)
    a = max(0, w−H, −x)

| Triple | Multiplicity | Triple | Multiplicity |
| --- | ---: | --- | ---: |
| 900 | y₉ | 810 | y₈ |
| 720 | a | 711 | I−a |
| 630 | w−a | 621 | H−w+a |
| 540 | Z−w | 531 | x+a |
| 522 | G−Z+w−a−x | 441 | R+w−x |
| 432 | S−w+2x | 333 | U−x |

The two moments supply y₃=S+3U and y₂=H+2G−2Z+S. The Lean proof checks the interval bounds at every step and then the count of every original label. No search over candidate inventories is used as a proof.

## Verification

[Source hashes and axiom audit](nine-verification.txt). A clean author replay used Lean 4.33.1 with Mathlib. The ten final numeric cases produced style warnings about redundant tactics. Both the counting theorem and the multiset construction passed the kernel and axiom checks. In a fresh copy run

```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for f in Fill Nine NineCheck; do
  lean -j1 -o "$f.olean" "$f.lean"
done'
```
