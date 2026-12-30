# An explicit half-plane Green estimate for A402155

Liuning Peng (@Magicalliuning), 30 December 2026. The draft was developed with Antigravity (Gemini). OpenAI Codex repaired the Lean proof, separated the analytic prerequisites and checked the endpoint terms. Apache-2.0.

For all integers $x,y$ with $y\ge1$, put $r=\max(|x|,y)$. In [DipoleField.lean](DipoleField.lean), `RotorLog.Ginf_dipole_err` proves

$$\left|G_\infty(x,y)-\frac{y}{\pi(x^2+y^2)}\right|\le\frac{100000}{r^3}.$$

Here $G_\infty$ is the actual Fourier integral of [GreenInf.lean](GreenInf.lean) with zero floor values, so $G_\infty(m,1)=q(m)$. This is an explicit analytic estimate. It does not yet bound rotor discrepancy by a constant.

## Endpoint terms

Write $\alpha(t)=2\log(\sin(t/2)+\sqrt{1+\sin^2(t/2)})$ and $h(t)=e^{-y\alpha(t)}-e^{-yt}$. [DipoleProfile.lean](DipoleProfile.lean) proves the derivative and integral estimates. When $|x|\le y$ a direct integral bound suffices. When $|x|>y$, three integrations by parts use $h'(0)=0$ and **$h'(\pi)=ye^{-\pi y}$**. In particular the latter endpoint contributes. After subtracting the exponential tail one obtains

$$\pi\left(G_\infty(x,y)-\frac{y}{\pi(x^2+y^2)}\right)
=\frac{y^3e^{-\pi y}\cos(\pi x)}{x^2(x^2+y^2)}
 + \frac1{x^3}\int_0^\pi h'''(t)\sin(xt)\,dt.$$

The residual boundary term is bounded by $|x|^{-3}$ and the absolute value of the displayed integral by $80000$.

The leading kernel is classical. See [Lawler and Limic, §8.1.1, Proposition 8.1.1 and Theorem 8.1.2](https://www.math.uchicago.edu/~lawler/srwbook.pdf#page=182) for reflection and the half-space asymptotic, [Kozma and Schreiber, equation (4)](https://arxiv.org/abs/math/0212156v2) for the higher-order planar potential-kernel expansion, and [Alper Ferudun, §3](https://oeis.org/A402155/a402155.txt) for the hitting law. Taking the reflected difference of the higher-order expansion is another route to the cubic order. Our contribution here is a direct Lean check with a numerical constant.

## Reproduction

In a Lean 4.33.1 project with the matching Mathlib, work in a fresh copy of the source folder and run

```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for name in GreenBase GreenBounds GreenInf DipoleProfile DipoleField; do
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$name.olean" "$name.lean"
done'
```

[Dipole.txt](Dipole.txt) records the hashes and the axiom check. GreenBase, GreenBounds and GreenInf were reused from a clean build after verifying the source hashes. The two added modules were compiled separately in fresh output directories.
