# Removing two local polynomial corrections

Liuning Peng with OpenAI Codex · Lean 4.34.1 · Apache-2.0

This is a conditional reduction for the two [Hasse–Weil continuation questions](https://github.com/google-deepmind/formal-conjectures/blob/afa871bc41c37d66121cea679f4e2c3553ac5e7a/FormalConjectures/Wikipedia/HasseWeil.lean#L54-L105).
The arithmetic inputs are open in this project. No proof of the general conjecture or claim of priority is intended.

## What the argument proves

Put $u_p(z)=\exp(-z\log p)$. Suppose that on $\operatorname{Re}z>c$, with $c\ge 1/2$, a function $f$ satisfies

$$
 D(u_2(z))f(z)=B(u_2(z))A(z),\qquad Q(u_3(z))f(z)=G(z).
$$

Here $A,G$ are entire and $B,D,Q$ are complex polynomials. Assume $Q\ne0$, $D(u_2)$ has no zeros in $\operatorname{Re}z>1/2$, and $A$ has no nonreal zeros in $\operatorname{Re}z\le1/2$.

The theorem `TwoPrime.remove_corrections` gives an entire continuation agreeing with $f$ on the stated half-plane. Where the first denominator might vanish, translate by $t=-2\pi i n/\log 2$. The values $u_3(z+t)$ are distinct for distinct natural numbers $n$, since a nonzero power of 3 cannot equal a power of 2. Choose a translate avoiding the real axis and the finite root set of $Q$. The quotient

$$
 \frac{G(w+t) A(w)}{Q(u_3(w+t)) A(w+t)}
$$

has nonzero denominator at $w=z$. Its numerator equals its denominator times $f(w)$ in the original half-plane, by the period of $u_2$. Cross multiplication and the identity theorem glue these local quotients, including at any common zero of the two correction factors.

## Connection to completed Euler products

`WeightOneData p f` describes the full Euler product, a polynomial bound for the excluded places and a completion of the product away from $p$ with an unknown bounded multiset of local roots. It is inspired by [the statement of HasseWeilWithTrueFactors](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/HasseWeil/EulerFactors/Statement.lean#L17). The library itself is not imported.

In the unitary variable $s=z-1/2$, the weight-one pole order is zero. The input requires the zeros of the completion to have real part $1/2$. Removing the conductor power and real-shifted gamma factors yields the nonvanishing condition on $A$ above. The completion formula is imposed only in the convergence half-plane. At gamma poles we use the entire reciprocal.

* `meromorphic_of_one` uses one such input.
* `entire_of_pair` uses two such inputs, at 2 and 3, for the same function. The resulting function is analytic on the whole plane and agrees with the original for real part greater than 3/2.

For a curve, one must still supply these inputs for the actual `WeierstrassCurve.LSeries`, particularly the comparison at every place away from the auxiliary prime, including bad reduction. The proof allows distinct correction polynomials at the two primes.

## Replay

With the pinned Mathlib available, run `lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false TwoPrime.lean`. The file includes axiom reports. No third-party proof sources are bundled.
