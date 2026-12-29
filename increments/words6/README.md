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

## Endpoints of three permutations

[Ends.lean](Ends.lean) uses three orders on six letters in which every
pair changes order. A slot is a first or last position in one order.
For a given letter x, suppose that for each of three distinct partners
there is a slot where only that partner can lie closer to the end than x.
Then x is an endpoint (`end_of_three`). Otherwise those partners must
occupy the three slots in question. Two are on the same side, in two
different orders. Every letter outside x and these two partners must
precede x from that side in the third order. This rules out the third
partner on either side, using a spare letter when needed.

If all six letters have endpoints, `slots` gives a bijection with the
six slots. Then `own_slot` says that if x and its partner lead on the
same side, x can approach that side with only its partner ahead of it
only at x's own slot.

## Obstruction with eight right vertices

[Eight.lean](Eight.lean), [Conflict.lean](Conflict.lean) and
[Period.lean](Period.lean) prove `exclude_tracks`. It rules out all
three-copy periodic tracks of the prescribed bipartite graph. The two
singleton omissions are 0 and 1. The other six omissions are the edges
of a complete graph on 2, 3, 4, 5.

For each missing pair, either member can be crossed only from an end
where at most the other member precedes it. Each of the four paired
letters has three possible partners, so the endpoint lemma applies.
Each singleton omission forces an endpoint directly. All slots are
therefore occupied bijectively.

Any demanded omission made exclusively of first letters must cross
each of them at its own slot. It cannot cross from the opposite end,
since the last letter there is a neighbour. The dual assertion holds
for last letters. The finite lemma `allocation` uses just the two
singleton slots. It selects one demanded omission among first letters
and one among last letters so every boundary has a selected letter on
at least one side. The two associated right letters then have a strict
constant order at every boundary. They share a neighbour, so this
forces alternation, contrary to right independence.

The finite cases are checked by kernel reduction. No table of
permutations or search log enters the proof. The finite-word bridge
and the coverage of smaller graphs remain separate steps.

## Replay

Use Lean 4.33.1 with Mathlib for that toolchain. From a Mathlib project with
the files in its root, run

```sh
for module in Alignment Ends Eight Conflict Period; do
  LEAN_PATH=. lake env lean -o "$module.olean" "$module.lean" || exit 1
done
```

The clean build printed only subsets of `propext`, `Classical.choice`,
`Quot.sound` for the listed results.
