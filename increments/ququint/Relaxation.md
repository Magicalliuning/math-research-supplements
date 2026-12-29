# An exact obstruction to the shared rectangle Gram relaxation

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 29 December 2026.

[Theorem `failure`](PseudoRank.lean) shows that the following matrix relaxation fails to prove the full [R2.H2](https://github.com/lefttosolve2/open-math-agents/pull/388015) compensation inequality. This is a **nonphysical** witness, not a counterexample to the conjecture.

## What is retained

Take $G=\mathbb F_5^2$, positive probabilities $p$ of sum one, and one real symmetric positive semidefinite matrix for each ordered $u,w\ne0$. For a genuine state the entries are

$$M_{uw}(x,y)=\operatorname{Re}(r_x\overline{r_y}),\qquad
r_x=\overline{z(x+w+u)}z(x+w)z(x+u)\overline{z(x)}.$$

The relaxation fixes every diagonal to the product of the four site probabilities. It ties off-diagonal entries with equal positive and negative index lists up to separate permutations. Symmetry also permits exchanging the lists. It uses the actual lists with repetitions, before any cancellations. No joint phase realization or rank constraint is imposed.

[Physical.lean](Physical.lean) proves inclusion for every full-support normalized input and identifies the off-axis energy as the sum of all block entries. These are the real cross-term identifications used in [the seventeen-site method](Seventeen.md). This obstruction is specific to the displayed relaxation and is separate from [the degree-eight sphere SOS barrier](https://gist.github.com/Magicalliuning/d2317af26d5a0d219b40534a647fd66f).

## Witness

Let $h=1+\sqrt{26}$. Give the origin probability $(1+h)/(25+h)$ and each other site $1/(25+h)$. Then $c=1/13$ and $C(u)=1/26$ for every nonzero shift. The relaxed matrices have zero row sums. Consequently $V=E=0$ while $D=12/8125$.

For each off-diagonal pair of index lists let $N_z$ be the total number of occurrences of site $z$ across both lists. Let $R_z$ count equal pairs of occurrences of $z$ **within** a list, summed over the two lists. Set

$$k=h^2/23,\quad \ell=k/24,\quad b=(2k-h)/23,\quad a=-(1+4b+4\ell)/24.$$

The off-diagonal entry, before division by $(25+h)^4$, is

$$a+bN_0-kR_0+(\ell/2)\sum_z R_z.$$

[The incidence identities](PseudoGeometry.lean) give the row sums. [PseudoGram.lean](PseudoGram.lean) proves a stronger positivity estimate for the unscaled matrices $Y$ for $0\le h\le7$. On every zero-sum real vector $f$ the quadratic form is at least $\|f\|_2^2/10$. Together with the row sums this proves positive semidefiniteness. [PseudoShared.lean](PseudoShared.lean) verifies the coefficient formula, and [PseudoWitness.lean](PseudoWitness.lean) verifies all constraints for the chosen probabilities.

The same strict estimate separates the witness from every genuine complex Gram block. A map from 25 real weights to their sum and the real and imaginary parts of a weighted phase sum cannot be injective. A nonzero vector in its kernel gives zero physical quadratic form and strictly positive relaxed quadratic form. [PseudoRank.lean](PseudoRank.lean) formalizes this argument. In particular even at this one interior magnitude array, an argument using only the retained constraints cannot force compensation. The conclusion leaves open what can be proved with additional phase relations.

## Replay

```sh
bash replay.sh PseudoGeometry PseudoGram PseudoShared PseudoWitness Physical PseudoRank PseudoCheck
```

Only Mathlib and the original problem definitions are needed by the mathematical modules. No numerical eigenvalue certificate is assumed.
