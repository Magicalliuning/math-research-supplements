# A component bound on the powers of two in terminal counts

Liuning Peng (Magicalliuning), developed with OpenAI Codex. This is a necessary condition on realizations of [MO 516850](https://mathoverflow.net/questions/516850), including the double-copy family from [yuka30240's note](https://lefttosolve.com/api/desk/board?problem=half-connected-spanning-subgraphs&since=3296439).

Let a and b be distinct terminals. Write Y for the number of spanning states whose every component reaches a terminal, B for those states that also separate the terminals, and m for the number of edges. In Lean, Blocks G a b r means that the interior can be labeled with natural numbers, constant across every interior edge, with each of the labels 0 through r−1 present. Additional labels are allowed. Thus one may take r to be the number of components after deleting the two terminals.

## The unrestricted problem

For **every** half graph and any such labels,

    2^ceil(r/2) divides B.

The terminal edge may be present. In [Boxes.lean](Boxes.lean), separate peels off one labeled part at a time by explicit embeddings. It places the terminal edge only on the remaining side. The three counts 2^m, Y, B multiply.

If B = 0 the divisibility statement holds immediately. Otherwise 2Y > 2^m and Y,B have no odd common divisor greater than one, since Y − B = 2^(m−1). Both conditions pass to each factor. A factor with an interior vertex has Y strictly below its total state count. It must be connected: otherwise Y=B, hence Y is a power of two strictly between two successive powers of two. It also has at least two edges. If its Y is odd, the forced-coloring criterion in [Parity.lean](Parity.lean) gives a proper two-coloring. The connected count is then odd, so B is even. Thus each peeled factor contributes at least one power of two to YB. This proves 2^r divides YB and m ≥ 2r. For positive r the half identity makes Y and B congruent modulo 2^r. Consequently 2^r divides B². The proof of half_split gives the stated exponent.

## The double-copy branch

For a successful piece with a nonempty interior, write B/2^m = b/2^h in lowest terms. [ConicCost.lean](ConicCost.lean) proves

    m ≥ h + floor(r/2).

Moreover **m = h precisely when the piece is bipartite with the terminals on opposite sides**. In that case the interior must be connected. This is a criterion among successful pieces, with no assertion of existence. The theorem tight_count starts from the actual half graph assembled from two copies and the fixed anchor, with the terminal edge absent in the piece.

Indeed the conic 17Y² = 16·2^(2m) + 4B² gives the same two factor conditions used above. The [normalized profile](ProductGap.lean) has Y = 2^(m−h)·2a and B = 2^(m−h)·b for odd a,b. Hence exactly 2(m−h)+1 powers of two divide YB, giving the bound. Equality m=h corresponds to B odd, and the rooted coloring criterion for the split count completes the argument.

The statements use the exact OMA graph definitions. [Author build output](cost-verification.txt) and [replay instructions](README.md#reproduction) are included. The unbounded-order question remains open.
