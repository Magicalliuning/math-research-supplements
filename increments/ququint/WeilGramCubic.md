# Two-Sided Sharp Cubic Trace Corridor on the `13 × 13` Even-Weil Gram Matrix (`WeilGramCubic.lean`)

Author: Liuning Peng (`@Magicalliuning`), with Antigravity (`Gemini Neon XHigh`).

## Mathematical Summary

For the `13 × 13` positive-semidefinite even-Weil Gram matrix $H(\psi) = V(\psi)^* V(\psi)$ (`Tr(H) = 1`, `Tr(H²) = purity(ψ)`), we establish the exact third-moment (`Sym^6`) spectral corridor:

1. **Universal PSD & Welch Cubic Lower Bounds (`purity_sq_le_weilGram_trace_cube`, `one_div_169_le_weilGram_trace_cube`)**:
   $$\frac{1}{169} \le \operatorname{purity}(\psi)^2 \le \operatorname{Tr}(H(\psi)^3).$$
2. **Exact Two-Sided Sharp Cubic Trace Corridor (`weilGram_cubic_lower_identity`, `weilGram_cubic_upper_identity`, `weilGram_cubic_corridor_of_lt_49_625`)**:
   Using the exact vanishing cubics $(x - \tfrac{1}{25})(x - \tfrac{2}{25})^2$ and $(\tfrac{37}{325} - x)(x - \tfrac{24}{325})^2$, every strict violation $\operatorname{purity}(\psi) < \frac{49}{625}$ traps $\operatorname{Tr}(H(\psi)^3)$ inside:
   $$\frac{1}{5}\operatorname{purity}(\psi) - \frac{148}{15625} \;<\; \operatorname{Tr}(H(\psi)^3) \;<\; \frac{17}{65}\operatorname{purity}(\psi) - \frac{37488}{2640625} \;<\; \frac{16657}{2640625}.$$
   At $\operatorname{purity} = \frac{1}{13}$, the corridor pinches to width $9.09 \times 10^{-6}$; at $\operatorname{purity} = \frac{49}{625}$, its width is $9.998 \times 10^{-5}$.
3. **Unconditional Cubic-Trace Purity Obstructions**:
   - $\operatorname{Tr}(H(\psi)^3) \le \frac{1}{5}\operatorname{purity}(\psi) - \frac{148}{15625} \implies \frac{49}{625} \le \operatorname{purity}(\psi)$;
   - $\frac{17}{65}\operatorname{purity}(\psi) - \frac{37488}{2640625} \le \operatorname{Tr}(H(\psi)^3) \implies \frac{49}{625} \le \operatorname{purity}(\psi)$;
   - $\frac{16657}{2640625} \le \operatorname{Tr}(H(\psi)^3) \implies \frac{49}{625} \le \operatorname{purity}(\psi)$.
4. **Exact Sharpness Witnesses (`weilGram_trace_cube_splitAlltop`, `weilGram_trace_cube_irredCubic`)**:
   Both Clifford-inequivalent cubic minimizers `splitAlltop` ($a^3 + ab^2$) and `irredCubic` ($a^3 + a^2b + ab^2 + 3b^3$) attain exact equality on the lower boundary:
   $$\operatorname{Tr}(H^3) = \frac{97}{15625} = \frac{1}{5}\cdot\frac{49}{625} - \frac{148}{15625}.$$
