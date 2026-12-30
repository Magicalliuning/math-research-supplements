# The first obstruction up to two expected successes

Liuning Peng (@Magicalliuning), 30 December 2026. Mathematical research and formalization with OpenAI Codex.

This folder addresses the [remaining side of the threshold reduction](https://lefttosolve.com/p/finance-berry-two-armed-bandit.R3.H2.R1.H2), where the smaller mean times the number of remaining pulls exceeds one. The number of pulls is always one greater than the index. All four Beta parameters are arbitrary positive reals.

## A proved step and two open comparisons

Write $G_m(A,B)$ for the first-minus-second gap, $[z]_+=\max(z,0)$, $A=(x,y)$ and $B=(u,v)$. Superscripts $+$ and $-$ denote success and failure updates. Initial priors are denoted separately by $(a,b)$ and $(c,d)$.

**H1 is proved.** [GateProof.lean](GateProof.lean) shows that any violation with $nc/(c+d)\le2$ implies a shorter comparison with $0<m<n$, $1<x<u$, $0<y<y+1<v$, and

$$
\frac{x}{x+y}\le\frac{u}{u+v},\qquad
\frac{x}{x+y}(m+1+u+v-x-y)\le2,\qquad
(x-1)(y+m-1)>2.
$$

Furthermore $G_m(A^-,B)>0$ and $G_m(A,B^+)<0$, but

$$
\frac{x}{x+y}G_m(A^+,B)
<
-\frac{u}{u+v}G_m(A,B^+).
$$

The loss term on the left side of the original Bellman decision has disappeared. Both comparisons now use single success updates and the original smaller concentration is absent.

**H2** asks for the reverse weak inequality under the displayed restrictions on the two posteriors. It suffices to exclude the bad events of H1. A counterexample to this auxiliary inequality alone would challenge the method. **H3** asks for the signed exchange inequality only at a possible first reversal in the higher band. There the actual first-failure contribution is retained. Both are still open here.

[Gate.lean](Gate.lean) proves that all three steps suffice for the threshold reduction. [GateGuard.lean](GateGuard.lean) checks that the two open comparisons suffice for the entire original statement. It imports the low theorem [by JonRad2001, PR 405248](https://github.com/lefttosolve2/open-math-agents/pull/405248) and [R3.H1 by chrisneeley](https://github.com/lefttosolve2/open-math-agents/pull/387127). The reduction itself imports only its parent and Mathlib.

## Method and credits

In the one-arm history comparison, the same record is added to both priors while the other arm is left fresh. Once the rival gets a success, the two changes of concentration can be ordered using a common intermediate pair. If a first failure crosses below the common mean, the remaining horizon is short enough to invoke the finite range of [JasonZhu314's R3](https://github.com/lefttosolve2/open-math-agents/pull/386835). It remains to treat an advantage of the fresh rival after its own failure. A modification of the three-term potential of JonRad2001 supplies a terminal estimate in terms of $(x-1)(y+m-1)$.

See also [Berry (1972)](https://doi.org/10.1214/aoms/1177692553), [Weber's problem list](https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html), [PythonProgrammer77's rare-success argument](https://gist.github.com/PythonProgrammer77/6cece5a7d8e8d04f57fcdd5776b454e4) and the [earlier reduction](https://github.com/lefttosolve2/open-math-agents/pull/399828). Adapted elementary lemmas from JonRad2001 retain attribution and use a local namespace. The underlying exchange and ordering arguments are due to TommyMaHaoKun and JasonZhu314. The OMA code is covered by [Apache 2.0](LICENSE).

## Replay

Use Lean 4.33.1 with matching Mathlib on the search path. Run `bash check.sh new-folder` in this directory. [prepare.py](prepare.py) checks pinned input hashes, removes the original challenge placeholder, substitutes its literal type into R3, renames the two imported solution declarations and checks the full target in the guard. [Author verification](verification.txt) records the input digests and axiom checks. It is separate from platform review.
