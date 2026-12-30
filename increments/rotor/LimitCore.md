# A common asymptotic constant for the rotor deficit and integer capacity

Liuning Peng (@Magicalliuning), with Antigravity (Gemini) and OpenAI Codex (GPT-6), 30 December 2026. Apache-2.0.

For the [A402155 walk](https://oeis.org/A402155) write $Q=q(0)$, $D(n)=n^2Q-(E_n-n)$, and $p_j=c(j,0)-[a(j+1)>0]$. Write $\Phi(k)$ for the least squared-gradient energy of a compactly supported integer potential on the upper half-plane, grounded on the floor and equal to $k$ at $(0,1)$.

[LimitCore.lean](LimitCore.lean) proves that there exists a constant $c_*\in[10^{-11},400]$ such that
$$
\lim_{n\to\infty}\frac{D(n)}n=c_*,\qquad
\lim_{N\to\infty}\frac1N\sum_{j<N}(p_j-jQ)=\frac{Q-c_*}2,\qquad
\lim_{k\to\infty}\frac{\Phi(k)-k^2/Q}{k}=\frac{c_*}Q.
$$
The first limit is over every natural input. The second is a **signed average of the price**. In particular this is not the supremum of the count discrepancy requested by [R1.H4](https://lefttosolve.com/p/oeis-a402155.R1.H4).

The [square-dilation comparison](GlobalComparison.md) propagates near-minimal values of $D(n)/n$ to every square multiple. Fix one sufficiently large such $n$ and approximate each large $N$ from below by $m^2n$ with $m=\lfloor\sqrt{N/n}\rfloor$. The gap is $O(\sqrt{nN})$. A logarithmic bound on each deficit increment makes the gap cost negligible after division by $N$. Thus the limit equals the lower limit. The [summation and jump-time identities](Tauberian.lean) give the other two conclusions. At the capacity jump time the correction is quadratic in a logarithmic error and is negligible on the linear scale.

This proof uses the actual process and Ho2ru's variational framework, with the [finite-box energy correction](EnergyBox.md) and the analytic estimates credited in the earlier modules. It does not evaluate the constant.

After [GlobalComparison.md](GlobalComparison.md), run `lake env lean -j1 -o LimitCore.olean LimitCore.lean` with the current directory on LEAN_PATH. The [individual checks](LimitCore.txt) used Lean 4.33.1 and matching Mathlib.
