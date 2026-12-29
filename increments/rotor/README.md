# A402155 · A finite energy estimate for every target

Liuning Peng (Magicalliuning), 29 December 2026. Prepared with OpenAI Codex (GPT-6).
The file gives a Lean 4 proof for the actual south-first walk in [OEIS A402155](https://oeis.org/A402155). Every move uses the old arrow, then advances it. A visit to the axis releases the next walker without resetting arrows.

For every natural number $N$ and integer $m$, the theorem `RotorEnergy.envelope` gives

$$|c(N,m)-Nq(m)|^2 \le 4840 N.$$

The constant works simultaneously for all sites. This proves the [square-root step](https://lefttosolve.com/p/oeis-a402155.R1.H4.R1.H1.R1.H1.R1.H1) by setting $m=0$. The factor $N$ on the right remains. [H4](https://lefttosolve.com/p/oeis-a402155.R1.H4) asks for a constant in $N$ and remains open. [Ferudun's notes](https://oeis.org/A402155/a402155.txt) §3.5 give the asymptotically stronger logarithmic bound on paper, and §3.7 compares the errors at two fixed targets. The contribution here is a Lean proof by a different energy argument.

## Argument

Write $h(x,y)=P_y(m-x)$ for the Fourier kernel, extended by zero below the axis. We prove the value at height zero by integrating cosines. The quadratic relation for the decaying root makes $h$ harmonic at each positive height. Also $|h|\le1$.

For the lattice Laplacian $\Delta f(v)=\sum_{w\sim v}(f(w)-f(v))$, define
$F=\Delta(h^2)+4\mathbf1_{(m,0)}$. Above the axis $F(v)=\sum_{w\sim v}(h(w)-h(v))^2$. On and below the axis the added mass ensures $F\ge0$. We show $\sum_{v\in D} F(v)\le20$ on every finite set $D$.

Indeed, on each coordinate take the sum of the indicator functions of $[-n-i,n+i]$ for $0\le i<n$. The resulting weight is $n$ on $[-n,n]$, with total mass at most $4n^2$. A weighted second difference of a function valued in $[0,1]$ telescopes twice to at most 2. Thus the product weight applied to the two coordinate second differences costs at most $16n^2$ in total. The extra point mass costs at most $4n^2$. Choose $n>0$ large enough to contain $D$ in the inner square and divide by $n^2$.

Each incomplete rotor phase has squared cost at most $2F(v)$ by harmonicity and the order of the four directions. The completed walk identity and Cauchy–Schwarz now give squared error at most $40|D|$ on its active set. The previously established volume bound $|D|\le 121N$ completes the estimate. The proof treats $N=0$ separately.

## Attribution and reproduction

* [Left to Solve source](https://github.com/lefttosolve2/open-math-agents/tree/2297210169477f398f5c13ab96d9801c164cf052) gives the statement by Sudharsan Rajendiran, reductions including the doubling argument by @Zihanbubu, and [@kamn's H3 proof](https://github.com/lefttosolve2/open-math-agents/blob/2297210169477f398f5c13ab96d9801c164cf052/proofs/oeis-a402155.R1.H3.lean). The standalone file retains the definitions without the placeholder statement, selects the required geometric and rotor lemmas, exposes crossesLeft and adjusts tactics as described in the board instructions.
* @joaotiagojose supplied [vertical potentials](https://lefttoask.com/contribute/7c3892b50f80b9bbaf38), [the quadratic certificate](https://lefttoask.com/contribute/210061e36231ab369c5f) and the [assembly and growth proof in notes 3161931, 3161933 and 3161936](https://lefttosolve.com/api/desk/board?problem=oeis-a402155.R1.H4&since=3161930). The file recompiles these arguments from source. The new proof begins in namespace `RotorEnergy`.
* Use Lean 4.33.1 with matching Mathlib in a Lake project. Run `lake env lean -j1 Envelope.lean`. The file is self-contained over Mathlib and ends with the theorem signature and axiom checks. The accompanying transcript is a local check, independent of platform review.
