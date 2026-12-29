# A three-terminal transposition and a one-state change

Liuning Peng (Magicalliuning), developed with OpenAI Codex. This is a sufficient construction strategy for [Philip Weiss's question](https://mathoverflow.net/questions/516850). The existence of an unbounded family satisfying its last conditions remains open.

Take two finite simple graphs H,K with ordered terminal triples (a,b,x) and (c,d,y). Identify the triples in order to obtain G. Interchange c and d in the identification to obtain G′. In each case the two embeddings must cover the final vertex set, intersect only at the indicated terminals, and have disjoint edge images. The last requirement excludes inadvertent loss of an edge in a simple-graph union. It suffices for one side to have no edges between the three terminals. This differs from gluing along two vertices, where swapping their identification preserves the connected count.

Write B(H,u,v) for the number of spanning states with two components separating u,v, and C for the connected count. Define

    D(H) = B(H,a,x) − B(H,b,x)
    D(K) = B(K,c,y) − B(K,d,y).

Then **C(G′) − C(G) = D(H) D(K)**. The counts are signed integers with no normalization. The proof uses the three-terminal partition method and the earlier two-terminal counting lemmas in [Core](Core.lean).

## Why the difference factors

A state on each side must have every component meet its triple. For such a state record three indicators of a terminal being separate from both others. The union is connected exactly when no terminal is isolated from the other two on both sides. This uses the fact that a partition of three labels into multiple parts has a singleton. See [triple_connected](Triple.lean).

For a fixed pair of states let u,v be the first two indicators on H and s,t the first two on K. The change in the connectivity indicator on transposing is (u−v)(s−t). If the third label is isolated on both sides, both differences are zero. Otherwise expand the two products of zero-one indicators. Summing factors independently gives [product](Contrast.lean). In [balance](Contrast.lean) the signed sum on one side equals D, since the state with three separate labels contributes zero, and two-component states isolating just the third label cancel in the difference of the two B counts.

## Consecutive counts

If D(H)=D(K)=1 and the total number of edges m is positive, one of the two simple graphs is half-connected exactly when

    2 C(G) ≤ 2^m ≤ 2 C(G′).

These are **weak** inequalities. Two consecutive counts cannot strictly enclose an integer. The theorem [unit_bracket](Transpose.lean) uses the equal total counts and the exact product. For a connected piece with distinct terminal labels, D is odd exactly when the piece is bipartite with the first two terminals in opposite classes. This is proved as delta_odd using [rooted parity](Parity.lean). In particular it is a necessary filter for a unit change. It does not guarantee that the change is small.

No near-miss estimate alone proves the displayed inequalities. The arithmetic and geometric hypotheses are checked in the Lean statements, with [axiom output](triple-verification.txt) and [replay instructions](README.md#reproduction).
