# Colour-preserving leaf replacement in cubic Halin graphs

Liuning Peng (Magicalliuning), developed with OpenAI Codex. Lean 4.33.1 and Mathlib. This directory studies fixed wiring at a distinguished leaf. It does not settle five-colourability of cubic Halin graphs or the subcubic six-colour conjecture.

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
