# Simultaneous approximation and control of one low bit

Liuning Peng (Magicalliuning) with OpenAI Codex assistance. [TwoMetrics.lean](TwoMetrics.lean) connects the [matching sign method](matching.md), [probability estimates](brackets.md), and [unlabeled coloring argument](bits.md). The power-of-two coloring criterion is credited to [yuka30240](https://lefttosolve.com/api/desk/board?problem=half-connected-spanning-subgraphs&since=3296078).

Choose m ≥ 16 and s ≥ 2 with 2^s ≤ m. Let k ≥ 8m with k+1 = 2^u. For any real number y in (1/3,1], there is **one** choice of columns in the two-clique construction such that for every matching permutation π the graph Gπ on 3k+1 vertices has

    minimum degree ≥ s,
    y − 2^(−m−6) ≤ R(Gπ) < y + 2^(−m−6),
    2^(k−u) dividing C(Gπ).

There is a transposition of the long-row labels taking one ordering π to σ for which

    C(Gπ) is divisible by 2^(k−u+1),
    C(Gσ) is not divisible by 2^(k−u+1).

Thus the same degree choices and the same prescribed real interval admit both values of the next binary digit. The theorem only asserts existence of one such transposition pair.

The specialization powers uses m=2^s, k=2^(s+4)−1 and y=1/2. For every s≥4 this gives order 48·2^s−2, with error at most 2^(−2^s−6). The shared zero suffix in base two has length k−s−4. The target connected count in the original problem is 2^(|E|−1), with many further zero digits required. This theorem does not force all of those digits, nor does it guarantee which side of the target a chosen graph lies on.

The argument first tunes the degrees so the non-isolation product approximates y. The bound on the two clique cores decreases with k once k≥4, so the error estimate applies at every width k≥8m. The chosen columns still have determinant of absolute value one. The coloring residue and signed sum therefore give the bit change without disturbing the real interval.

[Author verification](precision-verification.txt) and [replay instructions](README.md#reproduction).
