# Splitting terminal contacts and exact cut weights

Liuning Peng, with OpenAI Codex assistance. This part applies to the original simple-graph question on **every** order at least two. Both shared neighbors and a terminal edge are allowed. The unbounded-order question remains unresolved.

The known compression operation concentrates private neighbors at one terminal. Its monotonicity for all-terminal reliability is classical. See [Kahl, Extremal graphs for the Tutte polynomial](https://doi.org/10.1016/j.jctb.2021.09.004) for related work. Here the focus is simultaneous counting for every reverse assignment and a strict symmetric-difference inequality. No priority claim is made.

## A single family of states for all assignments

Fix two distinct vertices a,b. A compressed host H is a simple graph in which each neighbor of b other than a is also a neighbor of a. Given any set X avoiding a,b, exchange the two terminal incidences at each vertex in X to obtain H(X). In the host only the private neighbors of a can change. Every simple graph can be written in this form for any prescribed a,b by first moving all private neighbors of b to a.

Use all spanning subgraphs F of **the one fixed host H** having exactly two components, separating a from b. For each F:

1. Remove the terminals and examine the components of the remaining subgraph of F.
2. In each such component mark the vertices whose host has exactly one terminal edge there and whose edge was retained in F.
3. Count F once if some component contains a marked vertex in X and a marked vertex outside X. Multiple witnesses still contribute one.

Let W(X) be this count, C the number of connected spanning subgraphs, and T the number of all spanning subgraphs. Then

    C(H(X)) = C(H) + W(X)
    B(H(X)) = B(H) − W(X)
    Y(H(X)) = Y(H),   T(H(X)) = T(H).

[Switch](Switch.lean), [Contact](Contact.lean) and [Assignment](Assignment.lean) prove the identities. To see the bijection behind the second equality, take a separated state in which no marked component is split by X. Exchange all terminal incidences in every internal component having a marked vertex in X. This moves the required private edges. Shared contacts may also move because both edges are available in the host. The internal graph and the marked set stay the same, so the same rule inverts the operation. Conversely, a separated state on H(X) cannot have mutually inconsistent marked contacts in a single internal component. This accounts for all separated states exactly once.

## Consequences and limitations

* The theorem infinite_iff is an equivalence with [Weiss's original question](https://mathoverflow.net/questions/516850). For unbounded k one needs a compressed host on k+2 vertices and a set X with 2(C(H)+W(X)) = T(H). Moving the contacts gives the witness on the same order. An upper bound on the orders admitting that cut weight would give a global upper bound. No such bound or unbounded realization is proved.
* For the separate exact realization step of the double-copy route, [profile_iff](Assignment.lean) keeps the terminal edge absent and separates the tasks. First obtain qY(H)=xT(H), which does not depend on X. Then find X satisfying qB(H)=yT(H)+qW(X). This is necessary and sufficient for realizing (x/q,y/q) on that order when q is positive.
* [strict_xor](Xor.lean) proves W(X △ Z) < W(X)+W(Z) whenever both gains are positive. For each separated state the consistent assignments are closed under symmetric difference. This gives inclusion in the union of the two sets of counted states. The two sets have a common witness whenever both are nonempty. Keep all host edges except those incident to b. Compression ensures that the remaining vertices can still reach a. This witness includes all available interior paths and private contacts.

[VerifySwitch](VerifySwitch.lean) checks the left side of the unbounded equivalence against the expanded OMA definition. See [the Lean output](switch-verification.txt). No statement here assumes a graph exists for arbitrary integer counts.

## How small can a positive gain be?

Write n for the order and let d be the degree of b in the compressed host. If i and j are private neighbors of a assigned opposite labels, and a path of length L joins them in the interior of H, then

    W(X) · 2^(d+L+2) ≥ Y(H).

The theorem [path_gain](Gain.lean) works for every such path. It applies to the full graph even when a and b are adjacent. Given any wired state, force both private edges and the path to be present. Temporarily isolate b and find the resulting component of a. Restore every previously present edge at b except those going into that component. The result has exactly two components, separates the terminals and witnesses the cut. Recording the original bits at b, on the path and on the two forced contacts recovers the input. [Trim](Trim.lean) checks separation, coverage and the counting argument.

Whenever W(X) is positive, such a path exists and may be chosen simple. Since d and L are both at most n−1, the following coarser statement holds uniformly for every strict compression.

    C(H(X)) ≤ 2^(2n) · (C(H(X)) − C(H)).

In particular, if H(X) is a half graph and H is not, then the change in reliability is at least 2^(−2n−1). The bound is for a move from the compressed host. It places no lower bound on the absolute difference between two arbitrary nonzero gains.

## Comparing arbitrary reassignments

The starting graph G need not be compressed. Write G′ for the result of exchanging terminal incidences on X. On each graph separately count its separated states with two marks in one internal component on opposite sides of X, using the same definition of a mark as above. Call these counts P on G and Q on G′. The following identity is [exchange_identity](Directed.lean).

    C(G′) + Q = C(G) + P.

The consistent states on the two graphs correspond by the same involution as before, with each marked component moved as a whole. This proves the signed identity even when private contacts exist on both sides at the start. For a compressed host H and two assignments X,Z, the size of the set difference between the states counted by W(X) and W(Z) is exactly the directed count on H(Z) for X. The theorem directed_identity checks this independently of any ordering of their cardinalities.

When every vertex of G can reach a terminal, P is positive precisely when two private neighbors of the same terminal have opposite X labels and are joined by an interior path. This test is on the host graph alone. For a compressed H in which every vertex can reach a terminal, [conflict_iff](Cancellation.lean) likewise characterizes the nonempty directed difference. Two private neighbors must be connected in the interior, have opposite X labels, and have the same Z label.

Every nonzero directed count is at least Y/2^(2n) by the forced-path argument, also on an uncompressed graph. This gives an obstruction to the final correction from a near miss. Let T = 2^m. If C(G′) = T/2 and

    0 < 1/2 − C(G)/T < 2^(−2n−1),

then **both** P and Q are at least T/2^(2n+1). This is [half_cancellation](Cancellation.lean). Thus any such hit requires cancellation of two individually large terms. The result gives no positive lower bound of this size on their difference. See [author build output](directed-verification.txt) for the Lean axiom checks.
