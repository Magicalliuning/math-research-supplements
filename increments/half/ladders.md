# Consecutive connected counts and the price of adding ladder rungs

Liuning Peng (Magicalliuning), developed with OpenAI Codex. This note separates an exact construction of a one-count change from the location of the counts relative to half. It does not settle [MO 516850](https://mathoverflow.net/questions/516850).

Take any simple graph with marked a,b,x. Attach two new points p,q with just three new edges ap, bq, pq. The new marked triple is p,q,x. The old marks need not be distinct. Let Z(S) count states for which every component meets S. Define

    C = connected count,  T = total count,  U = Z({a,b,x}),
    L = Z({a,x}),  R = Z({b,x}),  D = L − R.

[RootLabels](RootLabels.lean) counts a one-vertex addition by conditioning on its new edge. [Rung](Rung.lean) applies this twice and then adds pq. [Rails](Rails.lean) gives the exact recurrences

    T′ = 8T
    L′ = U + R + 2L + 2C
    R′ = U + 2R + L + 2C
    U′ = 2(U + R + L + C).

Thus D′ = D. This is exactly the local signed difference in the [three-terminal formula](triple.md). For the starting graph consisting of one edge ab with x=b we have D=1. After at least two rounds there is no direct edge from either new mark to x. Closing by adding px or qx now gives two simple graphs with equal edge counts and connected counts differing by precisely one. Theorem [consecutive](Consecutive.lean) certifies such pairs on every even order from 18 onwards, including the strict upper bound below half.

## Why this cannot provide the desired bracket

Since C ≤ L,R ≤ U, one round gives L′,R′,C′ ≤ 6U and U′ ≤ 8U. Consequently U″ ≤ 52U whereas T″ = 64T. After eight rounds, the fraction U/T is at most (13/16)^4 < 1/2. It cannot increase in later rounds.

This holds for every starting graph. Whenever another graph attaches only at the final three marks, every component in the ladder piece must touch one of them if the union is to be connected. Hence **even an arbitrary growing partner at these marks cannot restore half** after eight rounds. See [no_partner](Consecutive.lean) for the embedding, coverage and edge-disjointness conditions and [the author-side output](ladder-verification.txt) for the Lean checks. The case of additional edges to older interior vertices remains outside this argument.
