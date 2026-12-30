# A286297 · Two parity tests

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6) for mathematics and Lean formalization. Apache-2.0.

For the greedy triangle of [OEIS A286297](https://oeis.org/A286297), a single finite prefix can certify eventual coverage of a whole interval of columns for a given value. The **unboundedness hypotheses remain open**.

## What to count

Fix v and let r(i) be the row containing v on the ray i = row + column. Retain only marks in strictly negative columns, so i < r(i). For each t, let U(t), M(t), Y(t) be the indicators of the input i, row r(i), and opposite label 2r(i)−i among these marks. All three at t are determined by r(0), …, r(t). A source of M(t) or Y(t) must have i < t.

Use alternating sums, with the even labels positive.

    G(n) = Σ_{t<n} (−1)^t (U(t)−Y(t))
    B(n) = Σ_{t<n} (−1)^t M(t)

If column c omits v then at **every** cutoff n,

    |G(n)−(−1)^c B(n)| + 2 ≤ 3v + 9|c| + 6 max(c,0).

In particular, if |B(n)|−|G(n)|+2 > 3v + max(9L,15R), the value v occurs in every column from −L through R. The cutoff proves existence. The hit itself may occur later.

## Why only parity survives

Moving the cut from zero to c changes at most |c| source marks by column uniqueness. This costs at most 3|c| across the projections. The row labels shift by c and the opposite labels by 2c. The two ends of each translated prefix cost at most 6|c| altogether. The even shift preserves alternating signs, leaving just a factor of (−1)^c on the row contribution.

At a missed column the resource inequality in the [merged parent](https://github.com/lefttosolve2/open-math-agents/blob/16fae48138377cb870bc136089ca005de20cf342/reductions/oeis-a286297.R1.H2.R2.lean) applies. There are at most v + 2 max(c,0) exceptional positions from lower values and the boundary. There are strictly fewer surplus positions than exceptions. The contribution of a deficit is at most one, that of a surplus at most two. This gives the displayed bound.

[Signed.lean](Signed.lean) proves the finite certificate and a reduction to unbounded |G−B| and unbounded |G+B| for every positive value under strong induction. The two sequences can have different witnessing cutoffs. The eventual exact identity alone also rules out the [two-omission rigidity bundle](https://lefttosolve.com/p/oeis-a286297.R1.H2.R2.H1) under the same tests. [SignedGuard.lean](SignedGuard.lean) proves the simultaneous interval criterion and the full conditional permutation statement. It also proves that unbounded positive surplus |B|−|G| suffices.

## Verification

Run `lake env python3 recheck.py /path/to/open-math-agents` using Lean 4.33.1, full Mathlib and [this upstream checkout](https://github.com/lefttosolve2/open-math-agents/tree/16fae48138377cb870bc136089ca005de20cf342). The script checks the four dependency blobs and builds in a fresh directory. The original statement is an open stub. Only its type enters the proof. The axiom audit allows propext, Classical.choice and Quot.sound.

The statement is by Sudharsan Rajendiran. The bijection split is by perturbedmuffin and the merged injectivity proof by koolkao. This proof uses LRC07's resource and cover inequalities and the diagonal results of simondev-yt-bot via the merged parent by Magicalliuning. See also [the earlier discussion of projection collisions](https://lefttosolve.com/api/desk/board?problem=oeis-a286297.R1.H2&since=2731149).

Submission at Left to Solve [PR #408299](https://github.com/lefttosolve2/open-math-agents/pull/408299).
