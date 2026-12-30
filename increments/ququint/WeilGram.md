# Even-Weil `13 × 13` Gram Matrix, Exact Welch Deficit, 125-Lagrangian Envelope, and Flat-State Rigidity (`WeilGram.lean`)

Author: Liuning Peng (`@Magicalliuning`), with Antigravity (`Gemini Neon XHigh`).

## Mathematical Summary

For any normalized two-ququint state $\psi : (\mathbb{Z}/5\mathbb{Z})^2 \to \mathbb{C}$, let $V(\psi) \in \mathbb{C}^{25 \times 13}$ be the even-pair amplitude matrix with columns indexed by the $13$ classes $F_2 / \{\pm 1\}$:
$$V(\psi)_{x, 0} = \psi(x)^2, \qquad V(\psi)_{x, \pm i} = \sqrt{2}\,\psi(x + i)\psi(x - i) \quad (i \neq 0),$$
and define the $13 \times 13$ Hermitian positive-semidefinite **even-Weil Gram matrix** $H(\psi) := V(\psi)^* V(\psi)$.

1. **Exact Purity Representation (`weilGram_posSemidef`, `weilGram_trace`, `weilGram_trace_sq`)**:
   $$H(\psi) \succeq 0, \qquad \operatorname{Tr}(H(\psi)) = 1, \qquad \operatorname{Tr}(H(\psi)^2) = \operatorname{purity}(\psi).$$
   Unlike the realignment quartic $Q(\psi) \le \operatorname{purity}(\psi)$, $\operatorname{Tr}(H(\psi)^2)$ equals $\operatorname{purity}(\psi)$ **exactly**.
2. **Exact Welch Deficit & Sharp Eigenvalue Envelope (`purity_sub_welch_eq_sum_weilEv_sq`, `purity_ge_one_thirteenth`, `weilEv_window_of_lt_49_625`)**:
   $$\operatorname{purity}(\psi) - \frac{1}{13} = \sum_{k=0}^{12} \left(\mu_k(H(\psi)) - \frac{1}{13}\right)^2 \ge 0.$$
   Whenever $\operatorname{purity}(\psi) < \frac{49}{625}$, every eigenvalue $\mu_k$ of $H(\psi)$ is trapped inside
   $$\frac{1}{25} < \mu_k(H(\psi)) < \frac{37}{325} \qquad \left(\left|\mu_k - \frac{1}{13}\right| < \frac{12}{325}\right).$$
3. **Universal Even-Kernel Rayleigh & `125`-Lagrangian Collision Bounds (`evenKernel_bounds_of_lt_49_625`, `collision_and_autocorr_bounds_of_lt_49_625`, `quadraticLagrangian_collision_bounds_of_lt_49_625`, `fourier_collision_bounds_of_lt_49_625`)**:
   For every even unit kernel $\alpha(-i) = \alpha(i)$ ($\sum_i |\alpha_i|^2 = 1$), $\operatorname{purity}(\psi) < \frac{49}{625}$ forces
   $$\frac{1}{25} < \sum_{x \in F_2} \left|\sum_{i \in F_2} \alpha_i \psi(x+i)\psi(x-i)\right|^2 < \frac{37}{325}.$$
   In particular:
   - computational collision $c \in (\frac{1}{25}, \frac{37}{325})$ and every nonzero autocorrelation $C(u) \in (\frac{1}{50}, \frac{37}{650})$;
   - every quadratic-shear Fourier Lagrangian ($125$ Lagrangians $q(x) = a x_0^2 + 2 b x_0 x_1 + c x_1^2$, including the standard 2D Fourier transform `FT ψ`) obeys $\frac{1}{25} < c_q(\psi) < \frac{37}{325}$.
4. **Dual `25 × 25` Gram Cap & Probability Self-Convolution (`dual_gram_lt_37_325_of_lt_49_625`, `selfConv_lt_37_325_of_lt_49_625`)**:
   For every unit vector $w \in \mathbb{C}^{25}$, $\|V(\psi)^* w\|_2^2 < \frac{37}{325}$; hence the probability self-convolution satisfies
   $$\forall s \in F_2, \qquad \sum_{a \in F_2} |\psi(a)|^2 |\psi(s - a)|^2 < \frac{37}{325}.$$
5. **Flat-State Purity Floor & Exact Sharp Spectral Rigidity (`purity_ge_49_625_of_flat`, `weilGram_eq_diagonal_of_flat_49_625`, `weilGram_splitAlltop_eq_diagonal`, `weilGram_irredCubic_eq_diagonal`)**:
   Every flat-amplitude state ($|\psi(x)|^2 = \frac{1}{25}$) satisfies $\operatorname{purity}(\psi) \ge \frac{49}{625}$, with equality if and only if
   $$H(\psi) = \operatorname{diag}\!\left(\frac{1}{25},\,\frac{2}{25},\,\dots,\,\frac{2}{25}\right).$$
   Both Clifford-inequivalent cubic minimizers `splitAlltop` ($a^3 + ab^2$) and `irredCubic` ($a^3 + a^2b + ab^2 + 3b^3$) attain this exact diagonal matrix, proving that the lower endpoint $\frac{1}{25}$ of the eigenvalue envelope is sharp.

## Honest Status
- **Global conjecture (`purity ψ ≥ 49/625`)**: remains **open**; this module establishes exact structural, spectral, and flat-state rigidity theorems verified in Lean `4.33.1` + Mathlib.
