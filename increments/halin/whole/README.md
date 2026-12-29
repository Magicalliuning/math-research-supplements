# Star chromatic index of cubic Halin graphs

Liuning Peng (Magicalliuning), developed with OpenAI Codex. Built with Lean 4.33.1 and Mathlib. This work continues the [leaf replacement results](../README.md) toward the classification problem posed in [Hu and Tang, Section 5](https://www.aimspress.com/aimspress-data/math/2026/1/PDF/math-11-01-124.pdf#page=9).

## Local lower bound

[Triangle.lean](Triangle.lean) proves that a triangle in an undirected graph of minimum degree at least three rules out four colours. The support condition `Rich` says that, after any two possible neighbours are excluded, at least one neighbour remains. No finite-order assumption is used. For simple graphs [Seam.path_square_iff](../Seam.lean) equates the local turn test with the usual definition. In a proper colouring two colours on a four-edge path or square necessarily alternate.

Consider a vertex x of the triangle and an edge xw going out of it. If both other triangle vertices see the colour of xw, avoidance of alternating turns forces w to miss both triangle colours at x. This is impossible at degree at least three. In particular xw cannot have the colour on the opposite side. Thus all three outgoing edges have the fourth colour, a contradiction by the same test.

The lower bound for cubic Halin graphs was proved in [Hu and Tang, Theorem 2.1](https://doi.org/10.3934/math.2026124). For related structural results on cubic graphs see [Dvořák, Mohar and Šámal](https://arxiv.org/abs/1011.3376). This is an independent local Lean proof, with no priority claim.

To reproduce, set this directory and its parent on LEAN_PATH in a Mathlib environment. Compile ../Seam.lean as Seam.olean and then Triangle.lean. The theorem `Halin.Whole.triangle_no_four` has no axiom dependencies.

## Plane-tree encoding and all-order lower bound

[Plane.lean](Plane.lean) uses the `Tree` type from [Model.lean](../Model.lean). Removing a marked tree leaf and orienting away from its neighbour gives a nontrivial ordered full binary tree. The plane order places the marked leaf before the first and after the last remaining leaf in the cyclic order. Conversely, adjoining that leaf to the root of any such tree, taking the ordered leaf path and closing it through the new leaf reconstructs exactly this family. The merge builds the path by adding one edge from the left subtree's last leaf to the right subtree's first. This description makes no restrictions on heights or on the choice of the two child trees.

The file proves looplessness, symmetry, three distinct neighbours at every vertex, and existence of a triangle. `Colourable A q` assigns exactly one label from a q-colour palette to each edge of A, with no requirement to use all labels. The labels agree on opposite orientations. `colourable_iff` translates the turn condition to properness and the absence of alternating simple four-edge paths and four-cycles. `four_impossible` covers every nontrivial tree, including the four-vertex graph. Compile Model and Triangle before Plane.
