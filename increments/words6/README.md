# Ordinary word representation on even left sides

Liuning Peng (Magicalliuning), with AI assistance from OpenAI Codex for the
argument, formalization and checks. This directory concerns the least size
of the right part for representation number four when the left part has
size six. The fixed-order extremal theorem of
[Colbrook and Drysdale](https://arxiv.org/abs/2609.35842v1) gives the
balanced bound. Their Lemma 6.1 also gives the four-copy upper bound.
See also [Mozhui and Krishna](https://arxiv.org/abs/2506.01057).
The fixed-side minimum is a separate question.

## Exact value for every even left side of size at least six

Let U(n) be the bipartite incidence graph of n left letters and all
subsets of those letters as right vertices. For every integer k ≥ 3,

**R(U(2k)) = k + 1.**

The list-based Lean statement is [EvenList.lean](EvenList.lean),
`Words6.EvenSide.main`. It applies to the ordinary representation
number with no permutation restriction.

[Even.lean](Even.lean) proves the following results in the namespace
`Words6.EvenSide` for ordinary uniform word representation.

* `universal` proves this equality, including the empty and full
  neighbourhoods. It is quantified over all k ≥ 3.
* `still_sharp` obtains the same value for the induced subgraph
  keeping just the right vertices missing between 1 and k−1 letters.
* `exact_of_omissions` covers every finite right side containing those
  neighbourhoods, allowing arbitrary further right vertices and repetitions.

The proof uses no enumeration at fixed k. Its lower bound is the
boundary argument below. Its upper bound uses a direct version of the
paired construction of Mozhui and Krishna and Colbrook and Drysdale.
Only 11 source modules are needed to check [Even.lean](Even.lean).
The smaller six-left witness and its minimality have separate proofs.

## The smallest four-copy witness on six left letters

**The minimum is eight.** [Main.lean](Main.lean) proves
`Words6.main` for Mathlib simple graphs on the disjoint union of a
six-element left part and an n-element right part. Both parts are
independent. The number is the least positive uniformity for which
two distinct letters alternate exactly when they are adjacent.

* `all_small` gives a three-uniform word for every graph with six
  left vertices and fewer than eight right vertices.
* `witness` gives a graph of representation number exactly four.
  On left labels 0 through 5, take one right vertex for each of the
  following **missing** sets and join it to every other left vertex.
  The sets are {0}, {1}, {2,3}, {2,4}, {2,5}, {3,4}, {3,5}, {4,5}.
* [Extra.lean](Extra.lean) gives a stronger sufficient condition.
  Arbitrarily many right vertices are allowed if at most seven different
  neighbourhoods have size between two and five. Multiplicities, leaves,
  isolated vertices and full neighbourhoods are unrestricted.

[Packed.lean](Packed.lean) gives a gap-free definition. A word is a
bijection from letters paired with copy indices to the consecutive
positions 0 through k|V|−1, increasing within each letter. The inverse
bijection reads off the letter at each position. `Before` interlaces
two letters in a specified orientation. `gap_free` proves equivalence
with the sparse position formulation used by [Minimum.lean](Minimum.lean)
and [Witness.lean](Witness.lean).

## Related results and scope

* [Glen, Kitaev and Pyatkin](https://doi.org/10.1016/j.dam.2018.03.013)
  determine the crown values. Their [preprint](https://arxiv.org/abs/1609.00674)
  uses cyclic blocks and their endpoints. The graph used here contains only
  two singleton omissions, so a six-pair crown hypothesis is unavailable.
* [Mozhui and Krishna](https://arxiv.org/abs/2506.01057v1) bound the
  representation number in terms of the smaller part. In particular,
  six left vertices allow four copies. [Colbrook and Drysdale](https://arxiv.org/pdf/2609.35842v1)
  prove the sharp fixed-order bound. Their balanced six-by-six case
  allows three copies, while their order bound at thirteen vertices
  allows four. See their [Lean project](https://github.com/miinadietrich/crown_graphs_maximise).
* [Ke Wang, Theorem 1.3 and Corollary 3.1](https://zenodo.org/records/22083624/files/Wiki239_submit_v1.pdf)
  give sufficient numerical bounds, including a formulation with distinct
  neighbourhoods. At k = 3 the numerical condition on the opposite side
  requires the number of pairs of distinct neighbourhoods to be below four.
* [Adam Henriksson, Theorem 1 and Lemma 5](https://zenodo.org/records/25093257/files/Crown-words.pdf),
  in *Bipartite words from counts of distinct neighbourhoods* (11 December
  2026), gives three copies for six distinct neighbourhoods on six vertices.
  His seven-set assertion uses a five-element ground set enlarged by a
  dummy vertex missing from every neighbourhood. Here the seven
  neighbourhoods are arbitrary on all six vertices.

These references give context for the argument. No priority claim is made.
All proofs below depend only on the listed Lean modules and Mathlib.

## Equivalence with list words

[Ordinary.lean](Ordinary.lean) uses the list definition in the
[Left to Solve crown statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wp-bipartite-graph.lean).
A witness is a list in which every vertex has count k. For distinct
vertices the two-letter filter has unequal consecutive letters exactly
on edges. The representation number is the infimum of the positive
admissible k in the extended natural numbers.

[ListOrder.lean](ListOrder.lean) characterizes each orientation of
alternation by prefix counts. [Positions.lean](Positions.lean) constructs
occurrence positions from those counts and reads a list back from a
bijection of positions. Hence `ListWord.packed_iff` is a two-way
equivalence at every multiplicity. [SixList.lean](SixList.lean) gives
the six-left minimum with this same list convention.

## Finite words and periodic extension

[Finite.lean](Finite.lean) stores a k-uniform word by k increasing natural
positions for each letter, all positions distinct. Reading them in order
gives an ordinary word, and recording the positions in any ordinary word
gives such columns. Gaps have no effect. `Starts` tests the two-letter
order x₀ < y₀ < x₁ < y₁ < … in one orientation. `Alternates` permits
either orientation. `Word` checks both independent sides as well as every
cross pair. `Rep.more` prepends the order of first occurrences and
`Rep.three` lifts the two smaller positive uniformities.

[Four.lean](Four.lean) supplies positions in a concrete 56-letter word
checked in the kernel. [Bridge.lean](Bridge.lean) extends the three-copy
positions periodically. `roll_alt` proves equivalence of finite alternation
and interlacing integer-indexed tracks, including the wrap between periods.
`no_three` then applies the obstruction below.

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

For these eight right vertices the missing sets are two singletons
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
permutations or search log enters the proof.

## Three-copy templates

[Bank.lean](Bank.lean) proves soundness of a position checker for three
copies. [Templates.lean](Templates.lean) contains all 26 explicit
templates and the kernel proof `all_templates`. Right letters are
identified by six-bit adjacency masks. Each template includes the
empty mask, all six singleton masks and the full mask. The low degrees
are included directly by inserting an isolated triple and, for each
left letter, placing a leaf just before and after its first copy and
just after its second copy. All pairs are rechecked.

[Masks.lean](Masks.lean) proves that every subfamily after any permutation
of the six labels also has a three-copy word. The proof allows a different
permutation for each family. This step certifies the templates themselves.
Coverage is proved below.

## Certified incidence table

[Columns.lean](Columns.lean) and [Pack.lean](Pack.lean) pack families
side by side into bits of natural numbers. Starting from the 26 templates,
five successive stages apply swaps with the next left label, retaining
the identity as one option. [Tables.lean](Tables.lean) provides the
six intermediate tables as numerals and proves each equality to its
defining recursion by kernel reduction. This gives 18,720 columns with
repetitions allowed. By `table_sound`, for each bit position j the masks
having bit j set form a simultaneously three-representable family. Thus
a nonzero bitwise intersection suffices to certify a family. The test below certifies the required intersections.

## Symmetry and the coverage test

[Canon.lean](Canon.lean) proves it suffices to consider a family with
lexicographically maximal membership vector under all left permutations.
[Walk.lean](Walk.lean) reads masks in order, branching on absence and
presence. It tracks the unused cardinality allowance, the swaps fixing
the masks already selected, and the intersection of compatible columns.
A branch selecting m may be dropped if a retained swap moves m earlier.
Such a swap preserves each earlier selected mask. Its image of m must be
new by injectivity, strictly increasing the membership vector. This
contradicts maximality, without any assumption on later choices.

[Pool.lean](Pool.lean) verifies the 56 distinct masks, their pruning
flags for all 15 transpositions and the universal membership of the
other eight masks. The theorem `sufficient` reduces coverage of **all**
families of at most seven masks to one explicit Boolean equality.
[Split.lean](Split.lean) provides the two rules for assembling subtrees.
[Coverage.lean](Coverage.lean) assembles 245 kernel-reduced subtrees
from Cases0 through Cases13 by 462 applications of the two splitting
rules. The root proves the entire test. The result `cover7` gives a
three-copy word for every family of at most seven distinct masks. Neither
the correctness of the proof generator nor an external solver is assumed.

[Blowup.lean](Blowup.lean) proves that for every uniformity k ≥ 2
one can pull the right side back along any map from a finite index set.
For repeated letters it replaces each old position by a short interval,
reversing the order of the copies in the first interval. This prevents
twins from alternating while preserving every cross pair.
[Transfer.lean](Transfer.lean) applies the result to the set of distinct
neighbourhoods and reindexes both vertex types. The stronger statement
in [Extra.lean](Extra.lean) uses the same root certificate and restores
all eight universally available masks before taking copies.

## Boundary constraints at arbitrary multiplicity

[Repetition.lean](Repetition.lean) proves that the periodic track test
is equivalent to ordinary alternation for every positive uniformity k.
It handles negative track indices and the join between consecutive words.
[Boundary.lean](Boundary.lean) derives a necessary condition
`Words6.EvenSide.necessary` when every triple on the left has a common
right neighbour. There are k boundaries with two sides each. The sets
crossed on any one side are nested. Each omission is crossed somewhere,
and one right letter can cross on only one side of a given boundary.
Two right letters with a common neighbour cannot have a strict forced
order at every boundary. This statement does not require a universal
right vertex or any prior permutation decomposition.

## All even left sides, lower bound

[Facing.lean](Facing.lean) and [Forced.lean](Forced.lean) prove
`Words6.EvenSide.lower`. For every k ≥ 3, suppose the left part L has
2k letters. For each nonempty D ⊆ L with |D| < k, require a right vertex
with neighbourhood L ∖ D. Then no positive uniformity below k+1 is
possible. This already applies to the incidence graph of all subsets
of L. Only the stated smaller collection of neighbourhoods is used.

Here is the argument. In a putative k-copy representation, each
singleton omission must be crossed at a slot. At any one slot all cuts
are nested, so two different singleton cuts cannot share it. Hence the
2k letters correspond bijectively to the 2k slots, and every nonempty
cut contains its slot's letter.

At each boundary take the right vertex missing the two facing letters.
Its cuts can only occur at this boundary, and both letters must be
crossed on one side. Mark this side. A cut there reaching another
letter from outside the pair must include the opposite letter too,
by nesting.

If all marks point the same way, reverse just one. Take the two right
vertices missing exactly the marked letters on their respective sides.
These missing sets are nonempty and smaller than k. Each chosen letter
must be crossed at its own slot. Indeed another cut on the same side
would have to include the opposite letter, and the only possibly
reversed mark is alone on its side. No cut on the other side is possible.
Consequently the two right letters have the same strict order at every
boundary. They share an unmarked left neighbour, so they alternate, a
contradiction. Lifting smaller positive multiplicities rules them out too.

## Constructing k+1 copies

[Paired.lean](Paired.lean), [Gaps.lean](Gaps.lean) and
[EvenUpper.lean](EvenUpper.lean) prove `upper` for any finite right side
when k ≥ 2. Index the k left pairs by i from 0 through k−1 and call
their letters b and a. Around the right occurrence numbered i+1,
the two copies of that pair occur in the order b, a, b, a. Insert
each right occurrence in one of four gaps according to its adjacency.

| Neighbours in this pair | Position relative to b, a, b, a |
|---|---|
| neither | before the first b |
| only b | after the first b |
| both | after the first a |
| only a | after the second b |

The intervening occurrences of the other pairs reverse their internal
order. Distinct left pairs exchange order between layers. The initial
right occurrences are ordered by reversing the complete order at
boundary 1. This breaks alternation between all distinct right letters,
even those with identical neighbourhoods. The formal proof gives
numerical positions and checks all three kinds of letter pairs.

## Standalone use

[Two standalone lemmas](standalone/README.md) give the list-based lower
bound and the list-to-position equivalence without any local imports.
Both were deposited as unverified lemmas in LTS Wiki. Their Lean
checks were performed separately by the author.

## Replay

Use Lean 4.33.1, Mathlib for that toolchain, Bash and Python 3. With
Mathlib built, run the following from the Mathlib project root, replacing
the path by the location of this directory.

```sh
bash /path/to/increments/words6/verify.sh
```

[verify.sh](verify.sh) compiles all 54 modules in dependency order into
a fresh directory. Append `even` to the command to check just the 17 modules
for the general even-side theorem including the list equivalence. All case data are included in the Lean sources.
The reported axiom sets are subsets of `propext`, `Classical.choice`
and `Quot.sound`. These are author-side checks.
