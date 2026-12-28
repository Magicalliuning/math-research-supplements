# Double-copy constructions for half-connected graphs

Liuning Peng (Magicalliuning), with OpenAI Codex assistance in mathematical development, Lean code and checking. Research increment 1, 29 December 2026 (UTC+8).

[Philip Weiss, MathOverflow 516850](https://mathoverflow.net/questions/516850) asks for infinitely many distinct orders of finite simple graphs with exactly half their spanning subgraphs connected. **The unbounded-order question remains open here.** The fixed graph and the idea of using two copies are due to [yuka30240, Left to Solve note 3296440](https://lefttosolve.com/api/desk/board?problem=half-connected-spanning-subgraphs&since=3296439). That note supplies the conic and discusses approximation. This increment gives a checked construction, an obstruction in the interior of the graph, and a spacing theorem for the arithmetic candidates.

## Exact reduction in a subclass

Take a simple graph H with k internal vertices and two distinct terminals 0,1 without edge 01. Let T be the number of spanning subgraphs, Y the number for which every component meets the terminals, and B the number of these for which the terminals lie in different components.

Identify the terminals of two copies of H and of the five-vertex graph D with edges 01,02,03,13,14,24,34. Keep all interiors disjoint. [Assembly](Assembly.lean) gives the embeddings. [Anchor](Anchor.lean) certifies (T,Y,B) = (128,68,16) for D. The two rooted counting tables are checked by the Lean kernel. The resulting simple graph has 2k+5 vertices. Its connected count is 68Y² − 16B² out of 128T². By [exact_double](Double.lean) the half condition is equivalent to

    17Y² = 16T² + 4B².

The theorem unbounded_double takes unbounded realizations by actual pieces to the exact order-set infinitude in the [OMA statement](https://github.com/lefttosolve2/open-math-agents/blob/cf4f644a8c586c1be922c73d55e6c4e995d32dd1/statements/half-connected-spanning-subgraphs.lean), credited to cenyejinxi. Excluding this subclass would leave the general problem open.

## Two restrictions

* [Prune](Prune.lean) and [Necessary](Necessary.lean) show that **every component after deleting both terminals must contain a vertex adjacent to exactly one of them**. In fact this holds for any nonempty set of internal vertices with no internal edge leaving it. Modulo 3 the conic forces both Y and B to be nonzero. At a common neighbor, all three nonempty choices of the two terminal edges have the same effect when testing Y. Removing both edges preserves Y modulo 3. Iterating on a set with exclusively paired contacts isolates it and gives zero. This also rules out twin terminals when k is positive.
* [Separation](Separation.lean) concerns the arithmetic candidates directly. Write the normalized coordinates as (2a/u,b/u) with u = 2^h. Assume positive odd integers a,b, both strictly below u/2, and 17a² = 4u² + b². Among all such points with heights in any seven consecutive integers, there is **at most one point**. For two heights h,h+j with j ≤ 6, a choice of sign makes the cross difference divisible by 2u². The norm identity then yields a dyadic unit. Scaling to denominator 128 reduces to x² = 17y² + 128² with |y| < 16, checked in the kernel. This statement uses the displayed arithmetic hypotheses. The graph theorems above do not rely on it.

No existence or distribution of exact graph realizations is assumed in these restrictions. Approximation alone does not provide the missing realizations.

## Reproduction

Use Lean 4.33.1 and a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with its dependencies. From that checkout run the following command with this directory's absolute path.

    lake env bash /path/to/increments/half/replay.sh

The script uses an empty output directory and the inherited Mathlib path. The nine modules were rebuilt from sources with Lean 4.33.1 in an empty output directory. [Verify](Verify.lean) checks the original definitions and conclusion and prints theorem types and axiom dependencies. [Verification output](verification.txt) comes from the author build. No independent review or platform approval is claimed. [SHA256SUMS](SHA256SUMS) records the Lean files. Core and Root adapt earlier [graph-counting work](../../half-connected/lean) and the split-count product proof. The graph definitions match OMA blob 3c982dedacf0ffc86fb17e18a5a062cddb4b3b30. No OMA conjecture theorem is imported.
