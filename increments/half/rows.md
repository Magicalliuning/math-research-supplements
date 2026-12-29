# Three rows with a fixed alternating sum

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. This extends the [permuted matching calculation](matching.md) to explicit families for all widths k ≥ 1. It gives a signed constraint at unbounded order and growing minimum degree. The exact half problem for an individual graph remains open here.

## Determinant

Use three disjoint rows A, B, I of sizes k+1, k, k covering the vertices. The long row is numbered 0 through k. Both short rows are numbered 1 through k. In a simple graph H allow arbitrary within-row edges, arbitrary A–I edges, no A–B edges, and only diagonal BⱼIⱼ edges between B and I. Define an integer matrix M of size k+1 with column 0 all ones. For j > 0, put Mᵢⱼ = 1 if both AᵢIⱼ and BⱼIⱼ are present, and zero otherwise.

Add A_{π(j)}Bⱼ for j = 1,…,k. The connected counts of the resulting graphs satisfy

    ∑π sign(π) C(Hπ) = (−1)^k k! det M.

This is [row_det](RowDet.lean). In a surviving state of the [general formula](Alternating.lean), all B vertices lie in distinct components, each with its own A. Therefore every BⱼIⱼ must be selected. All I vertices are now separated as well. All within-row edges must be absent, and each Iⱼ must connect directly to the indicated A vertex. Conversely these two-edge paths with the remaining A isolated give exactly one state per admissible matching. See [determined](ThreeRows.lean) and [paths_layout](RowDet.lean). The determinant is its signed enumeration. No planarity or acyclicity condition is imposed on H or on the subgraphs counted in C.

## A family in every width

[RowFamily](RowFamily.lean) constructs a host on Fin (3k+1) using exactly the edges AⱼIⱼ and BⱼIⱼ between rows for j > 0. Its within-row graph can be any choice W, including a different graph on each row. Only the identity ordering contributes to the signed enumeration, so det M = 1. The signed sum always equals (−1)^k k!. This holds for every W independently. In particular **the connected count varies with π** for each W. Replacing C(Hπ) by C(Hπ) minus the common target does not change the identity.

When W fills all three rows with cliques, [min_degree](DenseRows.lean) proves that every resulting graph has minimum degree at least k−1. This avoids a bounded-degree family. A signed sum with (k+1)! terms cannot by itself ensure an individual graph has a given count. In particular, the normalized signed value one is not a one-state difference between two specific graphs.

[Author verification](row-verification.txt) includes module hashes and axiom checks. See [replay instructions](README.md#reproduction) and [related work](matching.md#related-work-and-scope). For twisted graph families see also [Chromatic Polynomials for Twisted Bracelets](https://doi.org/10.1112/S0024609301008931), on chromatic polynomials. We make no claim of priority over transfer-matrix or determinant methods.
