# A four-term purity bound using 30 controlled phases

Liuning Peng (@Magicalliuning), with Antigravity (Gemini Neon XHigh). Proof repairs and review with OpenAI Codex, 30 December 2026.

[ThirtyBipartitionsProof.lean](ThirtyBipartitionsProof.lean) uses the original two-ququint definitions and a six-line decomposition of the nonzero shifts in $G=(\mathbb Z/5)^2$. For each line $i$ use the basis $e_i,h_i$ defined there. Write $c=\sum_x|\psi_x|^4$, and let $\mu_i,\nu_i$ be the collisions of the two marginals in these coordinates. Define $\gamma_{is}$ as the reduced purity of the $5\times 5$ matrix with entries
$$\omega^{-sab}\psi(a e_i+b h_i),\quad s\in\mathbb Z/5.$$
There are 30 indexed terms. The associated blocks of 20 Weyl labels each are disjoint. The calculation requires no assertion that their underlying unordered bipartitions are all distinct.

The identities $\sum_s\gamma_{is}=5(\mu_i+\nu_i-c)$ and $\sum_i\mu_i=1+5c$ yield, for every normalized state,
$$
\begin{aligned}
P\ge{}&\frac{13c^2-2c+1}{12}
+\frac{1}{25}\sum_{v\ne0}\left(r_{0v}-\frac{25c-1}{24}\right)^2\\
&+\frac14\sum_i\left(\mu_i-\frac{1+5c}6\right)^2
+\frac1{20}\sum_{i,s}(\gamma_{is}-\mu_i-\nu_i+c)^2 .
\end{aligned}
$$
Here $r$ denotes the squared Weyl overlaps. A strict violation of the conjecture therefore has the sum of the last three terms strictly below $13(c-1/25)(37/325-c)/12\le12/8125$. In particular the last sum without its factor is below $48/1625$. The [two cubic witnesses](CubicMinimizers.md) saturate this bound on purity. Their proven minimization here concerns flat amplitudes. The unrestricted [conjecture](https://arxiv.org/abs/2607.07197) remains open.

[ThirtyAudit.lean](ThirtyAudit.lean) lists the ten checks. The release corrects finite product sum arguments, an unnecessary last tactic, and a redundant simplification in the earlier draft. For Lean 4.33.1 with matching Mathlib, run the following from the source directory.

```sh
bash replay.sh Energy Shear Bridge ParentData Global Frame Minimum Variation Deficit Rows Extremal Alignment PhaseArc HalfPlane Lines PartialAlignment RowFormula FourShifts Generators LineForm Peak PeakPair PeakEnergy PeakSector GeneralPhase Bipartite ParityWindow Realignment WignerMoments CubicMinimizers ThirtyBipartitionsProof ThirtyAudit
```
