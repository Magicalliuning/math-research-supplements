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

## The six-vertex exception

[Prism.lean](Prism.lean), [SixVertices.lean](SixVertices.lean) and [Index.lean](Index.lean) prove the triangular prism has star chromatic index exactly six. Both ordered three-leaf trees, after restoring the removed leaf, give this graph. This known exception appears, for instance, in [Casselgren, Granholm and Raspaud, Section 3](https://arxiv.org/pdf/1912.02467#page=9) and [Hou, Li and Wang, Section 2](https://arxiv.org/pdf/2010.14349#page=3).

Here is the obstruction in five colours. Suppose a matching edge has the colour opposite it on the first triangle. The two other triangle colours are then forbidden at its far endpoint. The other two matching edges also avoid all three first-triangle colours by properness and the alternating-turn test. They must each use the one available colour at its far end, forcing an alternating turn on the other triangle. Therefore no matching edge can have the colour opposite it on either triangle.

All matching edges now avoid both triangle palettes. If two matching edges repeat a colour, the edge joining their ends on one triangle has a colour missing from the other triangle. There is then room for only one matching colour. Repeating this argument at another pair excludes a second triangle colour and leaves no room. Three distinct matching colours are equally impossible. Conversely, give each triangle the same three distinct colours and the matching the three remaining colours, once each. The proof checks the six-colour construction directly.

## Composable open fans

[Profile.lean](Profile.lean), [Fork.lean](Fork.lean), [Turn.lean](Turn.lean) and [Composition.lean](Composition.lean) compile in that order after Plane. In an open fan retain a stub at each port. An exterior colour may be repeated on distinct real ends. Each row records the stub colour and two sets of other colours bounding the possible first and second alternating steps after the stub. For example a two-step continuation after a stub of colour a uses an edge of colour b followed by a, including a possible final stub. A reported set is allowed to overestimate. The implications in the certificate all run in the safe direction for these upper bounds.

The theorem `compose` takes any two realizable child profiles and an admissible step to a realizable parent profile. There is one new root and a single link between the inner extreme leaves. The proof checks turns at the root, turns with exactly one attached edge at a child, and turns with two attached edges at a child. The last case is essential for a one-leaf child. The new step bounds also account for a previously dangling stub becoming an internal edge. The theorem `close_ok` checks that the three marks can meet one new vertex. They must be distinct at closure. Each pair must have total continuation length at most one because the two incident edges already use two of the three allowed steps.

These composition rules are sufficient. Their application to a whole family requires a separate inductive proof of coverage.
