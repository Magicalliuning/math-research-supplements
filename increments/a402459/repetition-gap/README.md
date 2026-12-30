# Repetition gaps and distinguishable continuations

Liuning Peng (@Magicalliuning), 30 December 2026. OpenAI Codex assisted with the mathematics, Lean implementation, checks and exposition.

## The gap

Take fixed ternary strings $p,b,q$, with $b$ nonempty. Lists are read from the units end. Write $w_m=p b^m q$, with the superscript denoting repetition. Call a word good if it is a canonical 0/1 word of length at least six and adding 1 to each digit gives a square. The original value can be a nonsquare.

If $w_m$ and $w_n$ are both good, $m<n$ and $m,n$ have the same parity, then

$$n\ge3m,\qquad n=3m\ \Longrightarrow\ |p|=|q|+1.$$

Write $n=m+2t$, $s=t|b|$. Apply the [contiguous deletion theorem](../square-blocks/) twice, deleting the first or last $2t$ copies. Keeping $p$ below the cut gives $m|b|+|q|<|p|+s$. Keeping $p b^m$ below it gives $|p|+m|b|\le |q|+s+1$. Thus $m\le t$ and equality fixes the two outside lengths. This is `Squares.gap` in [Repeat.lean](Repeat.lean).

## A short witness to distinguish two states

Let $A$ be any sublanguage of the good words. If $pq$ belongs to $A$, then for every nonempty $b$ there is a continuation $r$ of length at most $|q|+3|b|$ such that $pr$ belongs to $A$ and $pbr$ does not. In fact take $r=b^i q$ where $i$ is the first index for which membership changes. One of $i=0,1,2,3$ works because the gap theorem rules out simultaneous membership at exponents 2 and 4.

Suppose a summary of a read prefix has the following exactness property. Equal summaries imply the same membership decision in $A$ after appending **any** common continuation. Along an accepted word of length $L$, all $L+1$ prefix summaries, including the empty prefix, must be distinct. The summary for the one-trit word 2 differs from all of them. Consequently a summary with $N$ possible values can accept only words with $L+2\le N$.

This proof uses the usual language-theoretic idea of distinguishing continuations. It makes no assumption on a transition table. It applies in particular to deterministic finite automata. In the same setting `no_survivors` rules out an infinite sequence of strictly increasing prefix lengths each having some accepted continuation. The result concerns exact decisions. The flag of [scale-states](../scale-states/) remembers only one type of necessary inequality and has an infinite path.

## Relation to the conjecture

The theorem `finite_reduction` specializes to the [long primitive step](https://lefttosolve.com/p/oeis-a402459.R2.H1.R1.H2) of Himesh Neupane's [OEIS A402459](https://oeis.org/A402459). Given any finite exact summary for a language that covers every counterexample and consists of good words, checking lengths $L+2\le N$ is equivalent to the step. The covering language may omit the original-square and primitivity tests. No such finite cover of the required scope is constructed here. The conjecture remains open.

The finite-state question was motivated by [the proof of A224168](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a224168.lean) and [the uniform certificates for A315907](https://github.com/lefttosolve2/open-math-agents/blob/b50de886f4a29458aff1e64e9a6e8232d35e28b6/proofs/oeis-a315907.lean). This argument uses individual continuations, a different condition from equality of counts of successors in each class. The author's earlier HighMachine argument concerned arithmetic windows allowing illegal digits. The present theorem uses the shifted digits but dispenses with the original square in the gap argument. No priority claim is made.

Keep [square-blocks](../square-blocks/) beside this directory. In a Lean 4.33.1 Mathlib project run `lake env bash /absolute/path/to/replay.sh`. The script builds both sources and verifies the 20 axiom reports in Repeat.
