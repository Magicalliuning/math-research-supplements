## Centered Parseval identities

[Energy.lean](Energy.lean) proves both identities of H1 of [the minimum-axis reduction](Reduction.lean). Run `bash replay.sh Energy EnergyCheck` with the dependencies described in the README.

For a fixed shift $u$, write $r(u,v)=|\langle W_{u,v}\rangle|^2$ and $G(u,w)$ for the complex four-point correlation in R2. Then

$$\sum_v r(u,v)=25 C(u),\qquad \sum_v W(u,v)=25\sum_w |G(u,w)|^2-25 C(u)/13+25/676.$$

Taking the row $u=0$ gives the axis identity, while summing over all rows gives the total energy identity. In both cases remove the origin contribution $(1-1/26)^2$. The proof adapts the character, Parseval and autocorrelation arguments from [@longvvy's R2.H1](https://github.com/lefttosolve2/open-math-agents/pull/388642). The new part connects the two centered energies to the joint window.

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6). This is a proof of the new H1, not a proof of the global conjecture.
