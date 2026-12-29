# Bounded independence number forces bounded order at exact half

Liuning Peng (Magicalliuning), developed with OpenAI Codex assistance. The question is [Philip Weiss, MathOverflow 516850](https://mathoverflow.net/questions/516850). For context, [Kao, v0.2.0, Section 2](https://github.com/koolkao/half-connected-graphs/blob/b3377d297/NOTE.md) discusses isolation estimates on independent sets. [yuka30240, note 3295671](https://lefttosolve.com/api/desk/board?problem=half-connected-spanning-subgraphs&since=3295670) treats neighborhood diversity. The hypothesis used here bounds the cardinality of every independent set. The refinement argument draws on earlier work on cuts by the author. No priority claim is made.

## Statement and bound

Fix r ≥ 1. Write B(0)=0 and D(0)=0 and define

    B(t+1) = 3B(t) + 16r + 4,
    D(j+1) = D(j) + r + 1 + 2B(D(j)+r+1).

If a finite simple graph has exactly half its spanning states connected and has independence number at most r, then its order is **strictly less than D(r+1)**. These bounds are deliberately large. [IndependenceBound.lean](IndependenceBound.lean) proves order_lt and the following equivalence directly with the OMA graph definitions.

* There are half-connected graphs of unbounded order if and only if there are half-connected graphs with arbitrarily large independent sets.

The forward direction is the substantive one. This still leaves both equivalent assertions open.

## Cut weights

On any induced vertex set of size j+1, some vertex has at least floor(j/r) neighbors there. Otherwise the closed neighborhoods of a maximal independent set cannot cover that set. See [Stable](Stable.lean).

For each vertex subset X let w(X) be the number of edges crossing to its complement. Count both orientations of each cut. [CutSum](CutSum.lean) and [CutEnvelope](CutEnvelope.lean) give

    ∑_X (3/4)^w(X) ≤ ∏_{0≤j<n} (1+(3/4)^floor(j/r)) ≤ exp(4r) ≤ 2^(8r).

Remove a high-degree vertex and consider both possible colors when reinserting it in a two-coloring. With p and q neighbors of the two colors, the two multipliers sum to at most 1+(3/4)^(p+q). This proves the product estimate inductively. Grouping the exponents in runs of r bounds their geometric sum. The union bound for missing some cut of width at least 2(m+8r+2) is consequently at most 2^(−m−2), using (1/2)^w = (2/3)^w (3/4)^w.

## Refinement

Partition the vertices into classes, with m edges between classes. Grant free connections within classes. The modified probability has denominator dividing 2^m. It strictly exceeds half if any class contains distinct x,y. To see strictness, separate the component of x after removing y from all remaining vertices. All edges crossing this separation are incident to y. Retaining all internal edges leaves a disconnected state, but granting the x,y connection repairs it. The modified probability is therefore at least 1/2+2^(−m−1). See [FreeWires](FreeWires.lean) and [FailedCut](FailedCut.lean).

Every repaired state that was originally disconnected misses some cut splitting one of the classes. The tail estimate implies that a cut narrower than 2(m+8r+2) splits a class. Refining along that cut increases the number of classes and gives the recurrence for B. Thus for every t up to the order, at least t classes can be obtained with at most B(t) crossing edges. See [SmallCut](SmallCut.lean).

## Finding another independent vertex

Exclude any set U of at most u vertices. Produce at least t=u+r+1 classes. At most u meet U. At most r contain a vertex untouched by crossing edges, since representatives of such classes are independent. In a remaining class every vertex and each of its neighbors is incident to a crossing edge. This gives a vertex outside U of degree at most 2B(t). See [LowVertex](LowVertex.lean).

Exclude the selected vertices and their neighbors at every round. D(j) bounds the excluded size after j choices, and D(j+1) also allows the next partition. Order at least D(r+1) would give r+1 independent vertices.

[Author verification](independence-verification.txt) and [replay instructions](README.md#reproduction). The short module list is

    Core Assembly Prune EdgeBundle FairStates CliqueEstimate Stable CutSum CutEnvelope FreeWires FailedCut SmallCut LowVertex IndependenceBound
