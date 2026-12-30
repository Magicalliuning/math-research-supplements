# A joint square bound for Pauli moments with distinct charges

Liuning Peng · [ORCID](https://orcid.org/0009-0004-2819-1782) · 30 December 2026

Use the [physical two-copy cloning game](../physical/Game.lean) and [dressed Pauli words](../sos/Symmetry.lean). Fix two questions $x,y$, a pure input $\psi$, a word $b$ of Bob's operators and a finite list of Alice words $a_i$. The local private dimensions and the lengths of all the words are arbitrary. Both responses may depend on the full question. Write $g_x$ for the accepted part of the input on question $x$, and put

$$
r_i=\operatorname{Re}\langle g_x,A(a_i)B(b)g_y\rangle.
$$

The charge of a word is the bitwise exclusive-or of its four-bit masks. Each pair of bits encodes the Pauli label on one referee qubit, with zero standing for the identity. **If the charges of the $a_i$ restricted to the wires sent to Bob at $y$ are pairwise distinct**, then

$$
\sum_i r_i^2\le \|g_x\|^2\|g_y\|^2.
$$

[Family.lean](Family.lean) proves this as `sum_sq`. The criterion permits up to four different restricted charges when $y$ sends one qubit to Bob and sixteen when it sends both. The hypothesis keeps the same word $b$ across the list. In particular the summands cannot be chosen as independent overlaps from different realizations.

## Proof

For two distinct indices, move the first word onto the other side of the inner product. The common Bob word cancels up to a sign. The remaining Alice word has a nonzero charge on a wire tested by Bob at $y$. A stabilizer of $g_y$ therefore anticommutes with that word, and the real inner product vanishes. All vectors $A(a_i)B(b)g_y$ have norm $\|g_y\|$. Apply Cauchy–Schwarz to their linear combination with real coefficients $r_i$, treating a zero sum separately.

## Single-moment estimates

[Orbit.lean](Orbit.lean) prefixes the same Alice word with $N$ masks fixed by the accepted vector on the left and distinguished by Bob's wires on the right. All $N$ overlaps are equal. Hence the individual moment has absolute value at most $\|g_x\|\|g_y\|/\sqrt N$. This is an independent Pauli-word proof of the applicable cases of [Abdul-Hadi's competing Bell-pair estimate](https://github.com/nazeeh111/open-physics/blob/8af1d17f3744/problems/two-copy-cloning/paper/charges.tex#L131-L172). That paper also treats general products of local unitaries.

Number the questions $00,01,10,11$ in that order from zero. For the symmetrized real moment $m_{xy}$ let $a_x$ be the symmetrized squared norm on the left, with $a_0=a_3$ and $a_1=a_2$. [Symmetric.lean](Symmetric.lean) gives, for any $u,v\ge0$,

$$
 2\sqrt N\,uv\,|m_{xy}|\le u^2a_x+v^2a_y .
$$

For the five boundary pairs in the [level-two certificate](../level2), the masks provide $N=1,4,16,1,4$ for $00,01,03,11,12$ respectively. Compare the [earlier five caps](https://github.com/nazeeh111/open-physics/blob/8af1d17f3744/problems/two-copy-cloning/paper/retained.tex#L262-L279). The estimates here are valid for every input, with no stationarity assumptions. This note alone gives no new numerical upper endpoint.

## Reproduction

From a built Mathlib v4.33.1 workspace, run `lake env bash /absolute/path/to/word_bound/replay.sh`. The last file runs [12 axiom checks](Audit.lean). OpenAI Codex assisted with discovery, proof development, verification and writing.
