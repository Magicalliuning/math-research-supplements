# A uniformly invertible probability convolution in the reduced window

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 29 December 2026.

For every normalized complex state in the [joint window](Window.md), set $p(x)=|\psi(x)|^2$, with the unnormalized Fourier transform on $G=(\mathbb Z/5)^2$. Then every $v\ne 0$ obeys

$$1/85<|\widehat p(v)|^2<1/15.$$

Indeed, the two distinct terms at $v,-v$ are equal in the sum $A<6/4225$, so $(|\widehat p(v)|^2-1/26)^2<3/4225$. The stated rational bounds follow. The zero frequency is one.

Write $Kf(u)=\sum_x p(u-x)f(x)$ and $m=|\sum_x f(x)|^2/25$. For arbitrary complex $f$ the resulting estimate is

$$\frac{\|f\|_2^2-m}{85}\le \|Kf\|_2^2-m\le\frac{\|f\|_2^2-m}{15}.$$

In particular every vector admits a unique expansion in the 25 translates of $p$, even if some $p(x)$ vanish. This conclusion only assumes the joint window and normalization. It uses neither stationarity nor the one- and two-shear comparisons. It applies after the basis selection, without any assertion that the original coordinates have this property.

[Frame.lean](Frame.lean) proves the spectral and convolution inequalities, bijectivity and unique recovery. It uses Lean's `open private` to reuse the character lemmas in the local [Shear.lean](Shear.lean). To check from clean output run `bash replay.sh Energy Shear Bridge Frame FrameCheck`. The missing step is still a lower bound for the off-axis energy.
