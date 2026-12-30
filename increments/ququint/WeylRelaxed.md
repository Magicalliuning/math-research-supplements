# Why the exterior test needs pure-state realizability

Liuning Peng (@Magicalliuning), with OpenAI Codex, 30 December 2026.

[WeylRelaxed.lean](WeylRelaxed.lean) tests the scope of the [exterior reduction](MaskReduction.md). Its real arrays are formal inputs. No corresponding quantum states are assumed or constructed.

Let $Z$ be the vertical plane in $(\mathbb Z/5)^4$, and $0<q\le12/13$. Define
$$r_0=1,\qquad r_a=q/24\quad(a\in Z\setminus\{0\}),\qquad r_b=(24-q)/600\quad(b\notin Z).$$
Every nonidentity entry is strictly positive and less than $1/25$. The total is 25, the 24 smallest entries can be chosen to be $A=Z\setminus\{0\}$, the commutation penalty on $Z$ is zero, and the real symplectic Fourier equation $Kr=25r$ holds. Even so,
$$\sum_a r_a^2=49/25-q(24-13q)/300<49/25.$$
Using the same test inequality as in [PR 408315](https://github.com/lefttosolve2/open-math-agents/pull/408315), the exterior score is below $49/25$ for every real test vector. This works arbitrarily close to the binary endpoint $q=0$. At $q=12/13$ one recovers the constant nonidentity table from the SIC relaxation. The branch condition on commuting labels cannot by itself remove these real arrays.

See [WeylMask.md](WeylMask.md) for the original problem and sources. Append `MaskReduction WeylRelaxed` to the replay command there. The use of the private test lemma requires the accompanying file with its original module name.

The author-side build on Lean 4.33.1 passed with the three standard axioms. It emitted one style warning about the tactic sequencing operator.
