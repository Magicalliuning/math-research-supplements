# Full residue coverage can coexist with exclusion of half

Liuning Peng (Magicalliuning), developed with OpenAI Codex assistance. This sharpens the [tripartite tests](even.md) using the [exact multiplicity reduction](bags.md).

## At the original parameters

For K ≥ 2, take three parts each of size 2K, the 12K² test vertices of the earlier construction, and K−1 adjustable vertices each of degree 2K. One may also include any fixed list of independent vertices whose weights in the natural partition are odd. Call a neighborhood exceptional if it has loads 0, 1 and d−1 across the three parts in some order, where d is its degree.

* The count C is divisible by 2^(K+1) if and only if at least one adjustable neighborhood is exceptional. This is also equivalent to divisibility by 2^(2K). In particular an exact half requires an exceptional neighborhood.
* After **forbidding** all exceptional neighborhoods the remaining graphs still attain every even residue modulo 2^K at the same order and edge count. None is half-connected, including the graphs with residue zero.

[ValuationGap](ValuationGap.lean) and [MissingHalf](MissingHalf.lean) prove the results and more general parameter ranges. Having an exceptional neighborhood does not suffice for half. The full problem remains open.

## Twice the precision with the same tests

Let e count old edges lying within the blocks of a partition. If e+1 is smaller than the minimum part size, each part has a clean vertex even after excluding a chosen vertex z. Indeed an old edge has at most one endpoint in that part. If all tests at vertices other than z have odd weights, they separate each such vertex from the other parts and identify its color with its representative. A mixed block involving z would violate that separation. Splitting z off into a new color would make a test in another part see four colors. Thus any other partition has failed tests at two distinct vertices. See [PartCost](PartCost.lean) and [TwoFailures](TwoFailures.lean).

The failed tests supply 2K factors of two after repetition. For e = 2K−1, a partition other than the natural one has more than three blocks, so the factorial supplies the extra factor. For e ≥ 2K the old edges suffice. [TwicePrecision](TwicePrecision.lean) proves that all contributions apart from the natural partition disappear modulo 2^(2K).

## Which digit choices matter

By [WeightBound](WeightBound.lean), a neighborhood of degree d ≥ 3 has weight divisible by four exactly in the exceptional case. There the weight is 2^(d−1). Otherwise its valuation is zero or one. The natural partition contributes twice an odd multiplier times the product of the adjustable weights. This proves the jump in divisibility. The total edge count is large enough that a half graph would have to make the jump. For all nonzero even residues the previous construction therefore avoids the exceptional case automatically. For zero choose every adjustable load to be (2,d−2,0), of valuation one.

[Author verification](gap-verification.txt) and [replay instructions](README.md#reproduction). The module order for this group is

    Core Assembly Prune EdgeBundle PartitionColors ColorResidue ColorBudget FactorCost FirstBit StarExtension StarWeights StarFormula StarPacking Multipartite WideResidue FanDesign FreeDigits OddSupport CompareParts RepeatedTests ThreeWeights AllWords EvenResidues NeighborhoodBag BagReduction CarryTerms PanelReduction WeightBound Exceptional PartCost TwoFailures TwicePrecision ValuationGap MissingHalf
