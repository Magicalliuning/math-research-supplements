# A two-mass estimate for the level-two cloning certificate

Liuning Peng · [ORCID](https://orcid.org/0009-0004-2819-1782) · 30 December 2026

For the [unrestricted finite two-copy cloning game](https://arxiv.org/abs/2608.00930v1), let $s>2$ satisfy $s^3-2s^2-17s+2=0$. The Lean theorem [omega2_bracket_weighted](LevelTwo.lean) gives
$$
\frac{4+s}{16} \le \omega_2 \le \frac{575305062316}{10^{12}}=0.575305062316.
$$

This improves our [previous Lean upper endpoint](../level2) of $0.575307273834896658988$ by $0.000002211518896658988$. The [smaller written bound](../gram) of $0.57488965756$ still uses inputs outside Lean. The exact value remains open. The Lean definition of [the game](../physical/Game.lean) admits arbitrary positive finite private dimensions, all density matrices and both players' full dependence on the two question bits.

## Keeping track of the two masses

Keep the five level-two factors unchanged. Let $A$ and $B$ be the symmetrized squared norms of accepted vectors for the endpoint and mixed questions, so $A+B=2p$ at score $p$. In the earlier estimate every remaining moment was charged against $A+B$. Here a moment with questions $x,y$ has the following absolute bound. Question numbers use the order $00,01,10,11$.

| $xy$ | Bound |
| --- | ---: |
| 00 | $A$ |
| 01 | $(u^2A+v^2B)/(4uv)$ |
| 03 | $A/4$ |
| 11 | $B$ |
| 12 | $B/2$ |

We use [the Pauli-word perpendicularity argument](../word_bound) for the single-word estimate. The overlap constants are from [Abdul-Hadi's residual estimates](https://github.com/nazeeh111/open-physics/blob/8af1d17f3744/problems/two-copy-cloning/paper/charges.tex#L131-L172). The parameterized row uses $2uv\sqrt{AB}\le u^2A+v^2B$ in the averaged comparison. The choice $u=v$ recovers the [five caps used in the signed comparison](https://github.com/nazeeh111/open-physics/blob/8af1d17f3744/problems/two-copy-cloning/paper/retained.tex#L263-L279). No conclusions about the masses of near-optimal strategies are assumed.

## Exact integer check

[Price.lean](Price.lean) proves the table with denominators cleared. [Tree.lean](Tree.lean) evaluates two integers at once. The first two entries of the signed residual tree, which multiply $A$ and $B$ respectively, keep their signs. For all other entries use the absolute coefficient times the row of the table. [Apply.lean](Apply.lean) proves this procedure sound for every valid sparse certificate of the indicated format.

Take $u=218261$, $v=241816$, $D=4uv$, $S=10^{11}$. The kernel calculation [exact_charges](LevelTwo.lean) gives
$$
 (E,F)=(9716488646640249624995702149275136,
 9716488646640249612082459557124096).
$$
Both integers incorporate the factor $D$. By Cauchy–Schwarz and the five nonnegative blocks,
$$
16DS^2p^2 \le EA+FB \le 2p\max(E,F).
$$
For positive score, divide by $16DS^2p$ and round **up** to the stated rational bound. Zero score satisfies the bound directly. The proof uses no numerical assumption about the optimization that selected $u,v$.

## Reproduction and scope

Run `lake env bash /absolute/path/to/weighted/replay.sh` from a built Mathlib v4.33.1 workspace. This starts with the original [level-two engine and certificate](../level2), which have a separate module root. For the author check, the five new modules were built in a fresh directory against the previously compiled level-two certificate and the independently checked word estimates. The [11 axiom reports](Audit.lean) use only the standard Lean axioms. The integer evaluation itself reports only propositional extensionality. The earlier certificate's separate clean replay is tracked independently.

OpenAI Codex assisted with mathematical analysis, proof development, parameter selection, verification and writing.
