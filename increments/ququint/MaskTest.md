# A finite test for all hidden phases

Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6), 29 December 2026.

[MaskTest.lean](MaskTest.lean) replaces the full circle of free phases in [the exact recovery criterion](PhaseRecovery.md) by a finite test. It applies to any finite abelian group, any nonnegative magnitude array $m$, measured shifts $M$, and energy shifts $U$.

Take any binary coloring $f$ constant across every measured edge whose endpoints both have positive magnitude. For $u,w\in U$ and translates $x,y$ of the same rectangle, require all eight corners to be in the support. Repeated sites are counted with their multiplicities. Form the list

$$L(x,y)=[x+w, x+u, y+w+u,y].$$

Theorem `PhaseBudget.finite_iff` says that the measured products and magnitudes determine $E_U$ for every assignment **if and only if** every such coloring marks equally many entries of $L(x,y)$ and $L(y,x)$.

Only counts 0 through 4 are possible. Painting marked sites with a primitive fifth root and unmarked sites with 1 detects any unequal counts, regardless of the order of the ambient group. Conversely use the binary indicators of the level sets of an arbitrary free phase field. Equal counts give equality of the two lists of phase values up to permutation, hence equality of their products.

[Supports.lean](Supports.lean) proves a local and a global consequence. A passing coloring must agree on the middle edge of every supported four-term progression with step in $U$. With full support and $U$ all nonzero shifts, the criterion is exactly that every allowed binary coloring is constant. This is the usual connectivity condition on the measured support graph. On sparse supports it is the rectangle test that gives the exact condition.

This develops the SevenProbe-style information comparison described in [Coarse.md](Coarse.md). No synthetic arithmetic cohomology result is assumed.

```sh
bash replay.sh PhaseBudget PhaseRecovery MaskTest Supports MaskCheck
```
