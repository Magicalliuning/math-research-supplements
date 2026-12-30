# Quantitative price of unmeasured relative phases

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 29 December 2026.

Take any finite abelian group, measured shifts $M$, energy shifts $U$ and nonnegative magnitudes $m$. Use the [binary masks](MaskTest.md) constant across measured edges in the support. For each ordered pair of translates $x,y$ at $u,w\in U$, mark it if **some** allowed mask counts differently on $L(x,y)$ and $L(y,x)$. Define $A$ as the sum, over all marked pairs, of $a_xa_y$, where $a_x=m(x+w+u)m(x+w)m(x+u)m(x)$ for that $u,w$.

[Ambiguity.lean](Ambiguity.lean) bounds the largest possible drop in energy from the positive baseline by $2A$ and constructs a completion whose drop is at least $A$. All changes considered here must preserve the measured complex products of **the positive baseline**.

* For every free unit field $b$, $E_U(m)-E_U(mb)\le 2A$.
* For some free field $b$ of fifth roots of unity, $E_U(m)-E_U(mb)\ge A$.
* In particular, $2A\le E_U(m)-k$ is sufficient for all these completions to have energy at least $k$. The weaker condition $A\le E_U(m)-k$ is necessary.

For [R2](https://github.com/lefttosolve2/open-math-agents/pull/388015) use $k=D-V$ and the nonzero shifts as $U$. The estimate does not by itself control every normalized state.

[Randomize.lean](Randomize.lean) identifies the marked pairs with nontrivial characters on the finite additive group of compatible modulo-five labels. Translating the sum by a label that separates the pair gives zero. Thus the **mean** energy drop over that finite family is exactly $A$, proving the existence claim. Each pair contributes at most twice its marked weight because two unit phases have squared distance at most four. The argument concerns arbitrary support and all group sizes. It uses the [phase dispersion identity](PhaseRecovery.md).

```sh
bash replay.sh PhaseBudget PhaseRecovery MaskTest Randomize Ambiguity MeanCheck
```
