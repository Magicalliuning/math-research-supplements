# Commutation costs for small Weyl powers and exact exterior certificates

Liuning Peng (@Magicalliuning), 30 December 2026. Developed with OpenAI Codex. The Weyl self-duality proof and elementary character lemmas adapt the author's earlier drafts written with Antigravity (Gemini Neon XHigh).

For a normalized pure state on $G=(\mathbb Z/5)^2$, let $r_a$ denote the squared absolute value of its Weyl expectation. Write $V=G\times G$, $[a,b]=a_1\cdot b_2-a_2\cdot b_1$, and $K_{ab}=\operatorname{Re}\omega^{[a,b]}$. The conventions agree with [the original problem](https://lefttosolve.com/p/two-ququint-maximal-stabilizer-entropy). In particular $P=\sum_a r_a^2/25$. The problem of proving $P\ge49/625$ for arbitrary normalized complex states remains open.

## A penalty for any proposed set of small powers

Choose any finite $Z\subseteq V$ containing zero. Set $m=|Z|$,
$q=\sum_{a\in Z\setminus\{0\}}r_a$ and
$\Delta(Z)=\sum_{a,b\in Z}(1-K_{ab})$, with ordered pairs.
Let $X=1+25\delta_0-25r$, $Y=1_Z$, and
$\mathcal F Y(b)=\sum_{a\in Z}\omega^{[a,b]}/25$.
The exact identity in [WeylCertificates.lean](WeylCertificates.lean), theorem
`QuquintMask.projection`, is

$$
25\|2X-Y-\mathcal F Y\|_2^2+2\Delta(Z)
=1562500(P-49/625)+5000q+2(m-25)(m-50).
$$

It follows by expanding the square using self-duality of $r$, character orthogonality, and $\sum_a X_a^2=15625P-1200$. The norm uses the counting measure. At $m=25$ this yields

$$
P\ \ge\ 49/625+\big(\Delta(Z)-2500q\big)/781250 .
$$

Thus $2500q\le\Delta(Z)$ is a sufficient test for the conjectured bound at this state. It uses only the specified 24 nonidentity powers. By the [R2.H1 expansion and centered identity](Global.md), the same term $(\Delta(Z)-2500q)/781250$ lower-bounds $E+V-D$ in the notation of [R2](https://github.com/lefttosolve2/open-math-agents/pull/388015).

## When the 24 powers have small total

If $|Z|=25$ and some $a,b\in Z$ fail to commute, then $\Delta(Z)\ge 76/3$. Here is the counting argument.

* Take $c\in Z$ commuting with both $a,b$, choosing it nonzero whenever possible. Such a choice always exists because $0\in Z$. At most five members of $Z$ commute with all three. For nonzero $c$, this follows by injecting 125 translates of that common annihilator into $V$. For $c=0$, the choice forces the common annihilator in $Z$ to have size one.
* There are 22 points outside the triple. At most four of these commute with all three, since $c$ already belongs to the common annihilator. The other 18 points and the pair $a,b$ contribute at least 38 ordered noncommuting pairs.
* The real part $t$ of a nontrivial fifth root satisfies $4t^2+2t-1=0$, so each of the 38 costs is at least $2/3$.

Consequently, when $P\le49/625$ and $q<19/1875$, the set $Z$ equals its symplectic annihilator. It contains zero and is closed under sums and scalar multiplication. Thus it is a Lagrangian plane. Every outside power lies in $(1/90,31/450)$, and $Z$ consists exactly of zero and the labels of powers less than $1/90$. No bound on the other 600 powers is assumed. At $q=0$ one has $P=49/625$, with every outside power exactly $1/25$. See `incidence_gap`, `low_mass_structure`, `outside`, and `exact_sparse`.

## Reconstruction without choosing a coordinate basis

Omit any set $A$ of at most 24 labels and write $B=V\setminus A$. Define $T=25I-K_{AA}$ and $z=K_{AB}r_B$. The equation $Tr_A=z$ has a unique solution. At a largest coordinate of a vector in the kernel of $T$, its left hand side before subtraction has magnitude 25 times the maximum and the right hand side has magnitude at most 24 times that maximum. This also proves invertibility for any real kernel bounded entrywise by one on fewer than $d$ indices with diagonal term $dI$.

For every real vector $u$ on $A$ one has

$$
25P=\|r_B\|_2^2+2\langle u,z\rangle-\|Tu\|_2^2+\|r_A-Tu\|_2^2 .
$$

The first three terms are computed from the exterior. Their maximum is exactly $25P$, since $T$ is onto. Accordingly the universal R2.H2 claim is equivalent, for **any fixed** such $A$, to the existence of a test vector attaining at least $49/25$ for each normalized state. For $A$ containing 24 nonidentity labels this reads 600 nonidentity powers and the known $r_0=1$. Recovering the powers does not recover the amplitudes or prove the missing universal inequality.

## Sources and reproducibility

The conjectured value is from [Knipfer, Roman, Matcheva and Matchev, Eq. (59)](https://arxiv.org/abs/2607.07197). See [Correia, v1.0](https://zenodo.org/records/25349492) for local results and restricted families. Fourier invariance of pure-state overlaps has a substantial literature, including [Ozorio de Almeida et al.](https://arxiv.org/abs/quant-ph/0410129). The binary endpoint and a uniform pointwise rounding criterion were credited to @rough93 in [board note 2615459](https://lefttosolve.com/api/desk/board?problem=two-ququint-maximal-stabilizer-entropy&since=2615458). The observed numerical profile is discussed in [note 3352806](https://lefttosolve.com/api/desk/board?problem=two-ququint-maximal-stabilizer-entropy&since=3352805). The result here uses an aggregate mass test and an explicit commutation cost. No priority claim is made.

Use Lean 4.33.1 and matching Mathlib. From this directory run

```sh
bash replay.sh Energy Shear Bridge ParentData Global WeylCertificates
```

The file ends with the `#print axioms` checks. The earlier [Global.lean](Global.lean) chain credits @TheBeems and @longvvy and supplies the implication in both directions between the global bound and R2.H2.
