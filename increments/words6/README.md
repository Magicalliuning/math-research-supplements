# Six left vertices and ordinary word representation

Liuning Peng (Magicalliuning), with AI assistance from OpenAI Codex for the
argument, formalization and checks. This directory concerns the least size
of the right part for representation number four when the left part has
size six. The fixed-order extremal theorem of
[Colbrook and Drysdale](https://arxiv.org/abs/2609.35842v1) gives the
balanced bound. Their Lemma 6.1 also gives the four-copy upper bound.
See also [Mozhui and Krishna](https://arxiv.org/abs/2506.01057).
The fixed-side minimum is a separate question.

## Common-neighbour alignment

[Alignment.lean](Alignment.lean) proves a necessary condition independent of
the number of copies. Index occurrences of each letter on a periodically
repeated word by integers. A track gives the times of those occurrences.
Two tracks alternate if, after shifting the indices of one of them, each
occurrence of the other lies strictly between consecutive occurrences.

* `Words6.align` assumes increasing left tracks, no alternating left pair,
  the specified left-right alternations and a common right neighbour for
  every triple of left letters (repetitions allowed). It shifts all tracks
  so that each left layer precedes the next in full. Every right letter
  lies between corresponding layers when restricted to its neighbours.
  The key is uniqueness of relative shifts for nonalternating tracks.
* `Layers.cross`, `oneSide` and `width` identify the missing neighbours
  with the union of the letters crossed at the layer boundaries. Crossings
  at one boundary are all on one side and number at most the size of the
  missing set. Thus a right vertex missing one or two letters can move by
  at most one or two positions respectively.
* `Layers.strictConflict` forces two right tracks with a common neighbour
  to alternate if their order is strict and constant at every boundary.

For the proposed eight right vertices the missing sets are two singletons
and all six pairs on the other four letters. A triple avoiding a singleton
has the corresponding neighbour. A triple meeting both singletons avoids
a pair among the four remaining letters.

This increment proves the track reduction. The finite-word bridge, the
eight-vertex obstruction and the seven-vertex coverage are separate steps.
No minimum is claimed here.

## Replay

Use Lean 4.33.1 with Mathlib for that toolchain. From a Mathlib project with
the files in its root, run

```sh
lake env lean -o Alignment.olean Alignment.lean
```

The clean build printed only subsets of `propext`, `Classical.choice`,
`Quot.sound` for the listed results.
