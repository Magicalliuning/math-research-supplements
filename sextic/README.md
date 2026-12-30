# Sixth powers in prime-power trinomials

[Extended paper, 12 pages](main.pdf) · [LaTeX](main.tex) · [Sections 1–25](insert.tex) · [Proof repository](https://github.com/Magicalliuning/higher-power-trinomial-unified-lean/tree/main/w2_d5_rem18_and_d6_20261227)

For any prime $p$, and positive integers $e,c,a$ with $c<a$, the equation $x^6=p^{ea}-p^{ec}+1$ has no integer solution. This long version adds exponent boundary cases, reductions and height bounds to the short version. The sixth-power result here covers the minus sign only. Earlier results of F. Luca and L. Szalay imply the classification. Page 3 gives the references. The contribution is an elementary descent, quantitative arguments and formal proofs for the stated results.

The accompanying [quintic work](https://github.com/Magicalliuning/higher-power-trinomial-unified-lean/tree/main/w2_d5_rem18_and_d6_20261227/d5) treats both signs under the restriction $p\not\equiv1\pmod{5}$. It includes the eighteen residual cases. See the individual Lean declarations for formal coverage.

Compile `main.tex` with pdfLaTeX in this directory. The five successive section files have been concatenated into `insert.tex` in the order used for the archived PDF.
