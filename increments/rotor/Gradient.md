# Uniform finite differences of the half-plane dipole

Liuning Peng (@Magicalliuning), 30 December 2026. Original manuscript with Antigravity (Gemini), proof repairs and shifted-gradient estimate with OpenAI Codex. Apache-2.0.

[GreenDipole.lean](GreenDipole.lean) continues the [explicit Green estimate](Dipole.md). Five results below have individual axiom checks in Lean 4.33.1. They concern the kernel used in [Ferudun §3](https://oeis.org/A402155/a402155.txt). They do not by themselves prove bounded discrepancy.

Let $H(x,y)=y/(\pi(x^2+y^2))$ and $r=\max(|x|,y)$. For $y\ge0$, $r\ge4$, $0\le u,v\le1$ and $0<h\le1$, write $X=x+u$, $Y=y+v$. Then

$$\left|\frac{H(X,Y+h)-H(X,Y)}{h}-\frac{x^2-y^2}{\pi(x^2+y^2)^2}\right|\le\frac{1000}{r^3},$$

$$\left|\frac{H(X,Y)-H(X+h,Y)}{h}-\frac{2xy}{\pi(x^2+y^2)^2}\right|\le\frac{1000}{r^3}.$$

The horizontal expression takes the drop to the east. The vertical expression takes the increase going up, which is the drop to the south from the upper endpoint. The signs matter when counting real moves. For the gradient components being approximated, shifting the base by one unit east costs at most $700/r^3$ and $650/r^3$ respectively. A separate first-order Taylor estimate has remainder at most $100/r^3$ on the unit square.

The extension of the discrete Green comparison to the absorbing axis uses $G_\infty(x,0)=0$. In Lean the convention $0/0=0$ also covers the origin. There is no use of a differentiated asymptotic remainder.

After compiling the two sources in [Dipole.md](Dipole.md), run

```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o GreenDipole.olean GreenDipole.lean'
```

[Gradient.txt](Gradient.txt) gives the local verification summary.
