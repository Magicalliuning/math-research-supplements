# Colour-preserving leaf replacement in cubic Halin graphs

Liuning Peng (Magicalliuning), developed with OpenAI Codex. Lean 4.33.1 and Mathlib. This directory studies fixed wiring at a distinguished leaf. It does not settle five-colourability of cubic Halin graphs or the subcubic six-colour conjecture.

For every marked cubic Halin graph and every old star edge colouring from a palette of five, keep the old exterior and the three cut colours. Connect the root, first leaf and last leaf to the old parent, predecessor and successor, respectively. Exclude the identity replacement. A template may be relabelled by a global permutation of the five colours, with no change in wiring.

| Choice of internal colouring | Minimum leaves | Ordered minimizers | Reflection classes | Templates per minimizing shape |
| --- | ---: | ---: | ---: | ---: |
| Fixed including cut labels | 7 | 6 | 3 | 1 |
| Fixed internally only | 7 | 6 | 3 | 1 |
| Chosen separately on each input | 6 | 1 | 1 | 2 |

[Classification.lean](Classification.lean) contains the three minima, the sharp fixed classifications, mirror counts and template numbers. The unique six-leaf shape is `(((xx)x)(x(xx)))`. Representatives at seven leaves are `(((xx)x)((xx)(xx)))`, `(((xx)x)(x((xx)x)))`, `(((xx)x)(x(x(xx))))`. Reflection is only used for counting ordered trees. A free reflection of the template on individual inputs would change the template-count question.

## Gluing with distinct cut colours

[Seam.lean](Seam.lean) formalizes the simple-graph case of the [earlier boundary argument](../../research-20261229/supplements/F-星边着色/01-边界与粘合.md), with any palette and any number of cut edges of pairwise distinct colours. The vertices on the two sides are disjoint by construction. Each edge of the cut has one index and one shared colour. The real endpoints can coincide on either side. In a simple graph no pair of different cut edges has both endpoints in common.

* `path_square_iff` identifies the local test with proper colouring and the exclusion of alternating simple four-edge paths and squares. In a proper colouring every bichromatic four-edge path or square alternates.
* `gluing` is an equivalence. Check properness and the internal turns on each side, keeping the cut stubs as possible continuations. For each stub and other colour, add the two alternating continuation lengths, truncated at two. The sum must be at most two. For a pair of stubs sharing a vertex on one side, forbid simultaneous continuations by each other's colours at the two opposite endpoints. These are the three possibilities for the middle two edges of a violation. If the ports are separated on both sides, the last test is automatic by `separated`. Longer port-to-port connectivity data are unnecessary.
* For the shared-vertex test, consider the path with colours 1,2,1,2 and isolate its centre. Both length sums are two. The two opposite continuations still violate the star condition.

With a matching Mathlib environment run `lake env lean Seam.lean`. The file prints the axiom dependencies. No external solver is needed.

Related work includes [Hu and Tang, Lemma 3.1](https://www.aimspress.com/aimspress-data/math/2026/1/PDF/math-11-01-124.pdf#page=3) on an eight-leaf expansion and [Wang and Lu, Theorem 3.1](https://arxiv.org/abs/2402.04526) on bounded-treewidth instances.

## Ordered trees and extension to every input

[Model.lean](Model.lean) encodes marked cubic Halin graphs by planting the plane tree at the removed leaf. Its former neighbour has two ordered children, as does every other non-leaf. Conversely adjoining the marked leaf to the root and closing the ordered leaf path gives the old graph. The old predecessor is the last leaf of the complement and meets the first leaf of the replacement. The old successor meets the last. Unused natural numbers are isolated. The root has index 0 and children of v have indices 2v+1 and 2v+2. Each internal edge receives a colour via its unordered pair of endpoints. `Input.valid` checks the graph with a single real old leaf.

`transfer` proves a sufficient condition for extension including an optional directional exception. Every internal port must see only primary colours (the three cut colours) and alternating continuations with a different primary colour must stop after at most one step, except at pairs where the exterior has no continuation. `strict_fixed` handles the case with no exceptions. The permutation of the five colours is constructed for arbitrary old cut colours. No old edge changes colour.

For multi-file builds, use `lake env bash -c 'export LEAN_PATH="$PWD:$LEAN_PATH"; lean -o Seam.olean Seam.lean && lean -o Model.olean Model.lean'` in a Mathlib workspace with these files.

## Explicit upper bounds and genuine tests

[Audit.lean](Audit.lean) proves soundness of finite checks for the directed edges of the tree with its leaf path. [Certificates.lean](Certificates.lean) uses kernel reduction to check four old inputs, two six-leaf templates, and six seven-leaf templates. All tables are explicit, with zero-based colours. The comments give the corresponding one-based words, sorting edges by preorder endpoint pairs including the three cut edges last among edges of their respective first endpoint. Each internal table is checked at the actual tree and the old inputs are checked after attaching the single leaf.

[Upper.lean](Upper.lean) proves `six_yes` on `(((xx)x)(x(xx)))`. Its two preassigned templates work with the given wiring. Ask whether the old successor sees the predecessor's cut colour. A negative answer allows A, a positive answer allows B because the reverse incidence would give a forbidden turn. `seven_yes` gives a fixed template on each of three shapes and their reflections. Here x is a leaf, parentheses are ordered binary branching. The shapes include the earlier [seven-leaf construction](../../research-20261229/supplements/F-星边着色/02-七叶替换与无限族.md).

Compile Audit, Certificates and Upper after Model, in that order, using the same command pattern. A clean check on Lean 4.33.1 passed with only the standard axioms propext, Classical.choice and Quot.sound.

## Sharp adaptive minimum and a seven-leaf classification

[Ends.lean](Ends.lean), [Depth.lean](Depth.lean) and [Shapes.lean](Shapes.lean) follow Upper in this order. Every nontrivial universal replacement, even with unrestricted recolouring of the inside, has both extreme leaves at depth at least three. The proofs use the actual old inputs Ezero, Etwo and Ethree. Ezero forces all the primary colours at all three port vertices and excludes a common neighbour. Etwo and Ethree exclude a root-to-extreme edge by forcing an alternating continuation of length two against a positive old continuation.

Consequently six leaves are necessary and sufficient, with the unique ordered shape `(((xx)x)(x(xx)))`, equal to its reflection. At seven leaves even adaptive replacements have precisely the six ordered shapes of `seven`, all admitting fixed templates. Each comes from replacing exactly one of the six leaves of the minimum tree by a cherry. This also follows directly from the depth condition, without searching through colourings.

## Fixed internal labels

[Labels.lean](Labels.lean) proves `four_iff`, `normalized_iff` and `internal_iff` for each nontrivial tree and each individual internal colouring. Four explicit marked inputs suffice, allowing a different permutation on each input. The same internal colouring then works universally with a single preassigned triple of cut labels. In normalized form the exact criterion is readiness, primary colours at every port, and no second alternating step after a stub. A port has two internal edges so both other primary colours actually occur.

The all-forcing input Ezero first normalizes the internal colouring. On each of the other three inputs, two ports still have to see all three primary colours. Their two internal colour pairs have a singleton intersection. A successful relabelling fixes that common colour and both remaining primary colours. The third port of this input then rules out the second step in both primary directions. This argument only needs the four exhibited graphs, with no realizability assumption on abstract states.

## The six-leaf obstruction

[Obstruction.lean](Obstruction.lean) proves the local half-tree lemma without enumerating colourings. In a normalized strict template, look at an extreme triangle and its adjacent square. The edge from the root's child to the inner leaf of that half must have a primary colour. If it had a spare colour distinct from the opposite triangle edge, the two connecting edges would both be primary, yielding an alternating path. If it had the same spare colour, each connector would be forced to the other spare colour, giving an alternating square. Applying this argument to both halves forces a forbidden turn across the root. This excludes one internal pattern even if its cut labels are initially unspecified.

Build Labels, Obstruction and Classification after Shapes. The theorems count shapes and minimum menu sizes. They do not enumerate all valid colourings on each shape.

## Exact tests and larger palettes

[Semantics.lean](Semantics.lean) proves the marked-input and output equivalences with ordinary proper colouring and the path/square condition. It verifies the absence of loops, including on every recursively generated leaf bridge. `boundary` specializes the gluing criterion to arbitrary nontrivial replacements. [Criterion.lean](Criterion.lean) gives the exact condition on a prescribed template including its cut labels. It also gives necessary and sufficient conditions for adaptive choice and finite menus in terms of a finite boundary code. Only codes realized by actual old inputs are quantified over. This gives a finite state space without claiming to have listed its attainable subset.

[Larger.lean](Larger.lean) generalizes the construction to any simple exterior with a marked degree-three vertex and a palette admitting an injection from five colours. Start with a star colouring. Keep the exterior and all three cut colours, injecting the five template colours into the palette. The same pair A and B suffices. In particular `six_palette` applies at six colours. The lower bounds above concern five colours only. The result assumes the contracted graph already has a star colouring and does not prove the [general six-colour conjecture](https://www.openproblemgarden.org/op/star_chromatic_index_of_cubic_graphs) or the [induced line-graph block hypothesis](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-star-chromatic-index-of-cubic-graphs.R3.lean).

Compile Semantics, Criterion and Larger after Classification.
