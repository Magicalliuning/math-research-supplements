# Coupling the shifted root and a half-length return

Liuning Peng (@Magicalliuning), 29 December 2026. OpenAI Codex assisted with the argument, Lean proofs, checks and exposition.

Suppose $n\ge3$, $H=3^n$, and the natural roots satisfy

$$2y^2+1=2x^2+H^2,\qquad 2x^2<H^2\le3x^2.$$

Only the lowest $n$ trits of $x^2$ need to be 0 or 1. Put $g=\gcd(x,y)$. Suppose at least one of $(y-x)/g,(y+x)/g$ divides $H-1$.

For any $t>0$, let $T=3^t$. Test for $E=T-1$ or $E=T+1$ and an integer $r$ with

$$|r|<T,\qquad Ey\equiv r\pmod {T^3}.$$

This is the [signed return test](../signed-root-gap/) on the shifted **root**, including three identical initial blocks and the alternating complementary pattern described there.

## Result

Every such return satisfies

$$2t\le n,\qquad 3^{\min(n,3t)}<16Tg^2,\qquad T<16g^2,\qquad 3t\le n\ \Longrightarrow\ T<4g.$$

More generally, replace $g$ in all these inequalities by **any** positive $w$ prime to 3 such that $p\mid w(H-1)$ for either $p=y-x$ or $p=y+x$. No order, gcd cap or primitivity is required.

Consequently for each fixed integer $K>0$, all sufficiently long windows under the original half-return hypothesis have **no** signed return with $Kt\ge2n$. Equivalently all such widths are $o(n)$. The asymptotic step uses rational ABC through the earlier exponential-gcd finiteness theorem. No threshold is evaluated. [Applications.lean](Applications.lean) gives `factor_width`, `gcd_width`, the original list formulation `word_width`, and `vanishing`.

## Proof

The [half-return parametrization](../half-return-blocks/Arithmetic.lean) gives a positive denominator $D\le16w^2$ with

$$Dy=bH+a,\quad D^2 x^2=(aH+b)^2,\quad 2(b^2-a^2)=D^2,\quad 0<b<D,\quad 3\nmid D.$$

The size interval gives $3D^2<4b^2$, hence $D/2<|a|<3D/4$. We show $Ea-Dr\ne0$.

* For $n\ge3t+2$ use the [signed determinant lemma](../signed-root-gap/Separation.lean) with the second approximation $Dy\equiv a\pmod{3^n}$. It uses only the first $3t+2$ legal trits.
* Otherwise suppose $Ea=Dr$. Then $D\mid Eb$. We also have $D\mid (H^2-1)b$ from the chart. As $E\mid T^6-1$, the cases $n=3t\pm1$ give $D\mid8b$. The size interval forces $8b=7D$. But $D\mid8a$ too, so the norm would give an integer with square 17. See [Unit.lean](Unit.lean).
* For $n=3t$, $E\mid H\pm1$ implies $D\mid b\pm a$ for one sign. This forces $b\pm a=D$ and $4b=3D$, impossible.
* For $n+2\le3t$ write $Ey-r=T^3u$. The assumed equality gives $DT^3u=EbH$, so $0<9u<E$. Also $E/2<|r|<3E/4$. As $T^3\equiv\pm1\pmod E$, one of $r\pm u$ is divisible by $E$, impossible. These last cases are in [Coincide.lean](Coincide.lean).

Now $Ea-Dr$ is divisible by $2\cdot3^{\min(n,3t)}$ since both multipliers are even and both approximations hold. Its absolute value is less than $2TD$. Furthermore $0<Ey-r<3TH$ and $T^3\mid Ey-r$, so $2t\le n$. This proves the bounds in [Joint.lean](Joint.lean). For the last assertion, $Kt\ge2n$ implies $3^{2n}\le16^K g^{2K}$, possible for only finitely many windows.

## Scope and replay

These are necessary conditions for [the long primitive word problem](https://lefttosolve.com/p/oeis-a402459.R2.H1.R1.H2) from Himesh Neupane's [OEIS A402459](https://oeis.org/A402459). The [three-block classification](../signed-block-classification/) is a separate restriction on the input digits from one return. Here a direct determinant gives the stronger scale estimate. Neither a half return nor a signed root return has been forced for every candidate. [Checks.lean](Checks.lean) includes a genuine arithmetic window with a forbidden digit and a zero determinant outside the size range. No priority or platform acceptance is claimed.

Keep the adjacent directories `half-return-blocks`, `square-period` and `signed-root-gap`. In the [pinned short-order package](https://github.com/Magicalliuning/a402459-short-order-abc/tree/67241a264059f0b31b31664fccd2479cd5b874c7) run `lake exe cache get`, `lake build Solution` and `lake env bash /absolute/path/to/coupled-returns/replay.sh`. All 19 modules in the replay, including the reused sources, build afresh with Lean 4.35.0-rc2. The script checks 91 axiom reports. The author-side run reused compiled Solution and OAI dependencies including Steven Kearney's compatibility port of [OpenAI group 383](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/383.md). No older Lean binaries were mixed in.
