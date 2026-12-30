# Closing both upper endpoints in ternary suffix recovery

Liuning Peng (@Magicalliuning), 30 December 2026. OpenAI Codex assisted with the argument, proofs and checks.

## A reconstruction without the length or its parity

Let $P=3^k$ and $k\equiv2\pmod4$. Let $L\ge6$, $k\le L\le2k+1$, and let $x,y$ be natural numbers satisfying

$$2y^2+1=2x^2+3^L,\qquad 3^{L-1}\le x^2,\qquad y^2<3^L.$$

For even $L$, suppose all $L$ trits of $y^2$ are nonzero. For odd $L$ there is no internal digit hypothesis. Then $D=x^2\bmod P$ determines the entire triple $(L,x,y)$, simultaneously over this interval. For a fixed parity the uniqueness theorem is valid for every $k$, without the congruence on $k$.

This extends the author's [previous recovery theorem](../suffix-recovery/) beyond $L<2k$. [PR #408857](https://github.com/lefttosolve2/open-math-agents/pull/408857) recovers the root using a modular power. [Joint.lean](Joint.lean) proves a new sign rule that includes $L=2k$ and $L=2k+1$. See `Overlap.unique` for the fixed-parity result and `Overlap.read`, `together` and `word_read` for the common decoder.

## A forced missing digit

For a canonical even window of length $2n$, the shifted root satisfies $0.9\cdot3^n<y<3^n$. Suppose $z=3^n-y$ also lies just below a power, $0.9\cdot3^j<z<3^j$. Write $H=3^n$, $Q=3^j$. We have $H>9Q$ and

$$5HQ<6Hz-3z^2<6HQ.$$

Thus $y^2/(HQ/3)$ lies strictly between $3H/Q-6$ and $3H/Q-5$. Its floor is a multiple of 3. **The shifted square has digit 0 at index $n+j-1$**, an internal forbidden trit. This excludes a complementary collision between an even endpoint and a shorter even window. The more general `forbidden` applies to $y=AH-U$ whenever $H/Q$ is an integer at least two, $HQ=3^{i+1}$, $AU\le Q$ and $5HQ+3U^2<6AHU$.

## Decoding

Compute $a=(D+\lfloor P/2\rfloor)^{(P+1)/2}\bmod P$ by modular exponentiation. Let $b=\min(a,P-a)$. This is the unsigned residue of $y$. Use the first applicable row.

| Test | Recovered $y$ |
|---|---|
| $50b>21P$ | $P-b$ |
| $b$ odd and $4b>P$ | $2P-b$ |
| $b$ even, $10b<P$, and no $0\le j<k$ has $9\cdot3^j<10b<10\cdot3^j$ | $P-b$ |
| Otherwise | $b$ |

For odd length $2n+1$, the shifted root is odd and lies between $1.58\cdot3^n$ and $1.74\cdot3^n$. At $n=k$, its unsigned residue lies in $(0.26P,0.42P)$ and is odd. At $n=k-1$ it is above $0.42P$. At smaller $n$, the root is below $P/4$. An even length $2(k-1)$ has an even shifted root, so it cannot trigger the second row. At length $2k$ the root is odd by the square congruences modulo 32 with $k\equiv2\pmod4$. The third row now follows from the forced missing digit. The remaining shorter even roots are detected by the near-power test or the size bounds.

Recover $L=\lfloor\log_3(2y^2+1)\rfloor$ and $x=\lfloor\sqrt{(2y^2+1-3^L)/2}\rfloor$. The executable test also checks the full equality, length, top trit, suffix and all digits. No claim is made for arbitrary inputs that fail these tests.

## Exact scope

The scales $k=8\cdot2^j-2$ have $k\equiv2\pmod4$ and their closed intervals $[k,2k+1]$ partition the lengths starting at six. The first two trits of any input square must be 0. The theorem `Overlap.main` is the equivalence of the [original OEIS A402459 conjecture](https://oeis.org/A402459) of Himesh Neupane with the assertion that every such scale rejects all $2^{k-2}$ candidate suffixes. The step from the lists to the original natural-number statement and the finite check below six are included. The universal rejection remains open. No extrapolation from a finite search is used.

The carry-free shifted digit lemma is adapted from [the author's merged parity reduction](https://github.com/lefttosolve2/open-math-agents/pull/407195). The odd size bands build on [precision intervals](../precision-intervals/). The file imports Mathlib alone. In a Lean 4.33.1 Mathlib project run `lake env bash /absolute/path/to/closed-suffix/replay.sh` for a fresh build and axiom checks.
