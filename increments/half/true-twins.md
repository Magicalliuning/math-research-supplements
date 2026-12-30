# Adding an adjacent duplicate raises connectivity

Liuning Peng (Magicalliuning), with OpenAI Codex assistance.

Let F be any finite simple graph on at least two vertices. Choose a vertex v of degree d. Add a new vertex adjacent to v and to every old neighbor of v, with no other changes. Call the resulting graph J. Let C count connected spanning states.

[TwinMonotone.lean](TwinMonotone.lean) proves

    C(J) ≥ 2^(d+1) C(F).

The inequality is strict if F is connected and d ≥ 2. Thus the probability of all-terminal connectivity under fair independent edge retention cannot decrease, and it strictly increases under the latter assumptions. In particular cloning such a vertex of a half graph takes the probability strictly above half. This is a constraint on a graph operation and leaves [Weiss's unbounded-order problem](https://mathoverflow.net/questions/516850) open.

## Counting

[SingleStar.lean](SingleStar.lean) uses an arbitrary graph G on the other vertices and writes F as G plus a vertex with neighborhood S. A selected set U of edges at that vertex connects the state if and only if every old component touches U, identifying incident edges with their other endpoints. [DoubleStar.lean](DoubleStar.lean) exposes two subsets U and V of S and a bit for the edge joining the two copies.

Fix the state on G. For every successful U in F there are 2^(d+1)−1 successful choices in J keeping U on the first copy. The second copy just needs a selected edge, possibly the one between the copies. An additional choice uses the empty set at the first copy, the original U at the second and the edge between copies. These additional choices are disjoint from the preceding ones because no successful U is empty.

For strictness choose distinct x,y in S. The earlier [separating forest lemma](NoSelfNesting.lean) supplies an old state in which every component meets S and x and y lie in different components. Choosing just x at the first copy, all of S at the second, and the joining edge, gives a further successful choice. It has a nonempty, unsuccessful first set. This comparison works with the same old state on both sides.

The vertex to be copied is presented first, with arbitrary G and S. The ordered graph definitions and their incidence proofs are [here](Spoke.lean). The proof uses the author's earlier boundary lemmas developed with Antigravity/Gemini and the original [OMA definitions](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/half-connected-spanning-subgraphs.lean) credited to @cenyejinxi. No priority claim is made.

[Author check](true-twins-check.txt) and [replay script](true-twins-replay.sh). From a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with Lean 4.33.1 run `lake env bash /path/to/increments/half/true-twins-replay.sh`.
