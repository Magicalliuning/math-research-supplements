# Rounding the eleven nonexceptional parameters

The signed parameter is $q=(-1)^d e^{-\pi\sqrt d}$, where the order has discriminant $-d$. The table in [CMIntervals.lean](SerreUniformity/CMIntervals.lean) places

$$R(q)=\frac{(1+240q+2160q^2)^3}{q(1-q-q^2)^{24}}$$

within $4/10$ of the indicated integer for each of the eleven values of $d$ other than 3 and 4.

[IntegralTable.lean](SerreUniformity/IntegralTable.lean) supplies the analytic step. For $0<|q|\le 1/4000$ the tails of the Eisenstein series and Euler product have absolute values bounded by $20000|q|^3$ and $2|q|^3$, respectively. The first uses $(k+3)^4\le 81\cdot4^k$. The second uses only that all coefficients of the pentagonal series have absolute value at most one. These estimates imply $|j-R(q)|\le 1/10$ by factoring the differences of powers and bounding the denominator below.

Thus an integer value of $j$ is at distance at most $1/2$ from the tabulated integer and must equal it. Integrality is an explicit input. The theorem `integer_value_table` returns membership in the eleven-element list. The proof uses no assumption on the class number. A separate argument is needed for $d=3,4$.
