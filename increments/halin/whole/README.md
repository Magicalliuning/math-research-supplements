# Star chromatic index of cubic Halin graphs

Liuning Peng (Magicalliuning), developed with OpenAI Codex. Lean 4.33.1 and Mathlib.

**Theorem.** A cubic Halin graph has star chromatic index five exactly when it is not the triangular prism. The triangular prism has index six.

This answers the classification question in [Hu and Tang, Section 5](https://www.aimspress.com/aimspress-data/math/2026/1/PDF/math-11-01-124.pdf#page=9). Their Theorems 2.1, 3.2 and 4.1 give the general lower bound and classify the complete-tree and caterpillar cases. The earlier six-colour upper bound is due independently to [Casselgren, Granholm and Raspaud](https://doi.org/10.1016/j.dam.2021.03.007) and [Hou, Li and Wang](https://arxiv.org/abs/2010.14349). [Wang and Lu](https://arxiv.org/abs/2402.04526) study efficient decision on individual graphs of bounded treewidth and degree. Here the only exceptional order is six. We make no priority claim.

For a finite Mathlib `SimpleGraph`, [ClassificationByOrder.lean](ClassificationByOrder.lean) states `cubic_halin_five` and `cubic_halin_six`. Under `CubicHalin G`, the star chromatic index is five if and only if the vertex count differs from six. [Order.lean](Order.lean) defines the class by isomorphism with the plane presentations below. The condition only uses adjacency. No colouring, tree-height bound or distinguished vertex of the input graph is supplied as a hypothesis.

The [main proof](AllTrees.lean) is an induction on **every** ordered full binary tree with at least two leaves. A tree with n leaves in this encoding represents a graph on 2n vertices, since we restore one marked leaf. No fixed bound on order or height is used. The [earlier replacement theorem](../README.md) concerned the stronger extension requirement of respecting a prescribed colouring on the exterior. Here both child colourings can be chosen freely.

## Direct definition with the leaf cycle

[Contour.lean](Contour.lean) gives a second definition, `ByContour`, on the given vertex names. Traverse the characteristic tree in child order starting at the neighbour of a removed leaf. Record the parent-child edges and the leaf list separately. Every vertex must occur once, counting the marked leaf. Join consecutive leaves in the list with the marked leaf prepended and appended. The theorem `Contour.contour_iff` proves both directions of the equivalence with the recursive graph presentation.

[Standard.lean](Standard.lean) uses a symmetric colour function on adjacent ordered pairs, requires distinct colours at each vertex, and excludes alternating four-edge paths and four-cycles explicitly. It proves equivalence with the incidence formulation. Its main theorem `Halin.Whole.full_classification` states that for a graph supplied by the tree and cycle definition the minimum number q of colours equals 6 when the vertex set has size 6 and equals 5 otherwise. This statement mentions no boundary data.

## How the finite induction works

A fan is the rooted tree together with the path through its leaves. Give the root and both endpoint leaves a stub each. Even if we restore the final leaf with three different colours, the stubs of intermediate fans at distinct vertices can have the same colour. The proof uses this freedom.

1. Each tree gets a form determined entirely by its top branching. The eleven forms consist of the leaf, the cherry, the two three-leaf trees, a root with two non-leaf children, the four ways of combining a leaf with a three-leaf tree, and the two ways of combining a leaf with a tree of at least four leaves.
2. For each form we require a finite list of boundary bounds. Every entry must be realizable on **each** tree of that form. Across the eleven lists there are 411 entries. For a single leaf the assertion is direct.
3. For every ordered pair of forms and every required entry in the parent list, the certificate specifies one entry from each child and two five-colour relabellings. The kernel verifies both inverses and the local inequalities for all 7,988 instructions. The theorem `compose` then proves that the required entry is realizable on the actual parent tree. This proves the induction invariant `all_trees`.
4. Each form except the leaf and the two three-leaf forms has a checked closing entry. Restoring the marked leaf now gives five colours. The independent lower bounds finish the classification.

[Forms.lean](Forms.lean) gives the forms, their lists and the closing tests. [Witness.lean](Witness.lean) proves the soundness of the instruction checker. Files Row0 through Row10 each concern one left-child form, in declaration order. A row file lists the instructions in the order of the parent obligations, with a theorem for each right-child form. No search procedure is trusted. All finite checks reduce in the Lean kernel.

## Reproduction

From a Mathlib workspace use `lake env bash /path/to/whole/reproduce.sh`. The [script](reproduce.sh) builds the two parent modules and the full proof in a new output directory. A clean single-threaded Linux build checked all ordered pairs and the main theorems. The only dependencies reported for the classification were propext, Classical.choice and Quot.sound.

## Local lower bound

[Triangle.lean](Triangle.lean) proves that a triangle in an undirected graph of minimum degree at least three rules out four colours. The support condition `Rich` says that, after any two possible neighbours are excluded, at least one neighbour remains. No finite-order assumption is used. For simple graphs [Seam.path_square_iff](../Seam.lean) equates the local turn test with the usual definition. In a proper colouring two colours on a four-edge path or square necessarily alternate.

Consider a vertex x of the triangle and an edge xw going out of it. If both other triangle vertices see the colour of xw, avoidance of alternating turns forces w to miss both triangle colours at x. This is impossible at degree at least three. In particular xw cannot have the colour on the opposite side. Thus all three outgoing edges have the fourth colour, a contradiction by the same test.

The lower bound for cubic Halin graphs was proved in [Hu and Tang, Theorem 2.1](https://doi.org/10.3934/math.2026124). For related structural results on cubic graphs see [Dvořák, Mohar and Šámal](https://arxiv.org/abs/1011.3376). This is an independent local Lean proof, with no priority claim.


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

## Induced line-graph application

[LineBlocks.lean](LineBlocks.lean) proves the conclusion of [Deldor14's R3.H3 step](https://github.com/lefttosolve2/open-math-agents/pull/278785) for selected edges admitting an injection into the edges of a cubic Halin host which preserves adjacency. The proof also applies to subrelations of the host line graph. The host supplies five colours if it has order other than six, and six always. In a prospective alternating four-vertex path of the selected relation, the two outer edges must meet the two middle edges away from their common endpoint. Otherwise properness and injectivity identify the first with the third edge, or the second with the fourth. This leaves exactly a forbidden turn in the host.

This covers a restricted case. A general induced block of a subcubic multigraph need not have such an embedding. The six-colour conjecture remains open here. [Checks.lean](Checks.lean) and [verification.txt](verification.txt) provide the axiom audit and source hashes.

## Extracting actual colourings

[The Python example](colour.py) consumes the same state and instruction lists as the proof. It accepts x for a leaf and (LR) for a binary node. Use `python3 colour.py '(((xx)(x(xx)))(x(x(xx))))'` for an eighteen-vertex example. Input leaves exclude the marked leaf, which is added automatically. Vertex numbers start at zero in preorder, with the marked leaf last. The triples in the output give both ends of an edge and its colour, with colours starting at one.

The program independently checks the edge set against the tree plus the full leaf cycle, verifies properness and checks the size of every two-colour component. [The test script](test_colour.py) also builds an open fan for every instruction, checks alternating turns and compares the computed continuation lengths with the certified upper bounds. Its regression suite includes 6,917 ordered shapes with two to ten unmarked leaves, 200 larger random trees and two 4,096-vertex combs. These exercises test the extractor. The Lean proof is independent of Python.
