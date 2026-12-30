# The reflected middle of a ternary square shift

Liuning Peng (@Magicalliuning), 30 December 2026. OpenAI Codex assisted with the mathematics, Lean implementation and checks.

[The Lean reduction](oeis-a402459.R2.H1.R1.H2.R2.H2.R1.lean) addresses the [nonzero suffix step](https://lefttosolve.com/p/oeis-a402459.R2.H1.R1.H2.R2.H2) of [the merged decoder](https://github.com/lefttosolve2/open-math-agents/pull/408857). Himesh Neupane posed the original [OEIS A402459](https://oeis.org/A402459) question. The digit and length reductions are due to YizhiJiao and walterreade. This is a conditional reduction submitted in [batch #411364](https://github.com/lefttosolve2/open-math-agents/pull/411364). Both new hypotheses remain open.

## Testing the input suffix

Write $k=11\cdot 2^j$, $k\le L<2k$, and $D=X\bmod 3^k>0$. The decoder specifies a shifted root $z$ with $2z^2+1=2X+3^L$. Suppose the original word has no trit 2. For each $a\le k$ with $a<L$, the low $a$ trits of the shifted square equal

$$S_a=(D\bmod 3^a)+\lfloor 3^a/2\rfloor.$$

If $3a>L+2$ and $S_a=r^2$, the [square-suffix estimate](../square-blocks/) forces $L=2a$ and $z+r=3^a$. In particular, for $a<k$ and $3a>2k+1$ this test works without knowing $L$ in advance. The strict proper-cut condition matters when $L=k$.

## The two cases

In the reflection case set $P=3^a$. The original square would have to equal $d+Ph$, with both blocks on 0 and 1 and

$$d=r^2-\lfloor P/2\rfloor,\qquad h=\lfloor P/2\rfloor+1-2r.$$

Moreover **even $a$ forces $9d<P$ and odd $a$ forces $P\le3d$**. Thus the top two trits of the low block are 00 in the even case, while its leading trit is 1 in the odd case. H1 asks for nonsquareness using these constraints alone.

For the parity argument take any $V=3^t$ with $t\le a$ and $2r\le V$. The low $a+t$ trits of $z^2$ have value $P(V-2r)+r^2$. Since all these trits are nonzero, $PV\le2P(V-2r)+2r^2+1$. As $r^2<P$, this implies $4r\le V+1$. Take $Q=3^{\lfloor a/2\rfloor}$ and $V=3Q$. For even $a$ one has $r<Q$, giving the claimed upper bound on $d$. For odd $a$ one has $r>Q$, so $2r>3Q$. If $3d<P$, the remaining legal digits give $6d<P$, contradicting the lower bound on $r$.

For instance $(a,r)=(6,20)$ and $(7,43)$ give $(d,h)=(36,325)$ and $(756,1008)$. Their shifted words are squares. The respective original integers $236961$ and $2205252$ lie strictly between consecutive squares. These are numerical checks of the two cases.

H2 treats the remaining decoded inputs. It excludes every proper square suffix in the stated range and requires $|z^2-3^{2s}t^2|^2\ge3^{L+s}$ for every $0<s\le L-4$ and natural $t$. This is the uniform distance estimate from the same [square-block proof](../square-blocks/). The formulation in the file uses an unsigned error bound to avoid truncated subtraction.

## Replay

Use Lean 4.33.1 in an OMA project with the exact merged parent module `OMAReductions.R_oeis_a402459_R2_H1_R1_H2_R2` built. Run `lake env bash /absolute/path/to/replay.sh` to rebuild the reduction and check all 22 axiom reports. This is author-side verification, separate from a platform verdict.
