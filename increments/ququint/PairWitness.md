# The two-direction shortcut fails inside the window

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 29 December 2026.

The [three-direction sufficient inequality](HalfPlane.md) concerns twelve nonzero shifts and 300 Weyl powers. The analogous inequality on just the two coordinate directions would use eight shifts and the threshold $8/625$. [PairWitness.lean](PairWitness.lean) proves that this version fails in the same joint window.

## Exact separating state

Index rows and columns by $0,1,2,3,4$. Divide the following Gaussian-integer array by $\sqrt{90041}$.

$$
\begin{pmatrix}
120 & -60+2i & -2i & 2i & -60-3i \\
-37 & -2i & 59-7i & 60 & 2i \\
60-i & -37+5i & -60+5i & -60-3i & -37-3i \\
60 & 97 & -60+5i & -60-4i & 97-2i \\
97-i & i & 60-4i & 60+4i & 0
\end{pmatrix}.
$$

The vector is normalized. For the unnormalized Weyl overlap powers $r(u,v)=|\langle W_{u,v}\rangle|^2$ of this normalized vector, the sum on the two directions is

$$\sum_{u\ne0,\ u_0u_1=0}\sum_v(r(u,v)-1/25)^2
=\frac{21030053664067391788}{25\cdot 90041^4}<\frac8{625}.$$

Yet $P=5171769283367844221/90041^4>49/625$. The example refutes only the proposed two-direction estimate. It leaves [the original conjecture](https://arxiv.org/html/2607.07197v1#S4.E59) and the three-direction estimate open.

## Kernel verification

[RowFormula.lean](RowFormula.lean) applies the Fourier expansion of the autocorrelation row to evaluate the centered Weyl power sum exactly and rewrites the window as a sum of rational squares. [IntegerRows.lean](IntegerRows.lean) evaluates the Gaussian-integer correlations in Lean's kernel, splitting the full sum into five exact blocks. The witness was found by numerical search and rounding. The kernel proof uses only the displayed integer data and finite arithmetic. No search output is assumed.

```sh
bash replay.sh Energy Shear Bridge ParentData Global Deficit Rows Frame Minimum Variation Extremal HalfPlane RowFormula IntegerRows PairWitness PairCheck
```
