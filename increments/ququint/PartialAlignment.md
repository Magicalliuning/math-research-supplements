# Strict bounds from eight or twelve shifts

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 29 December 2026.

This extends the [independent modulation test](PhaseArc.md) to selected shift directions. For $U\subset G\setminus\{0\}$ put

$$B_u=\sum_x|\psi(x+u)||\psi(x)|,\qquad
M_U(f)=\sum_{u\in U}|\langle W_{u,f(u)}\rangle|^2,\qquad
B_U=\sum_{u\in U} B_u^2.$$

Call the test at level $k$ satisfied if **some** $f$ has $M_U(f)\ge k B_U$. A sufficient condition, proved as `fromSector`, is that for each $u\in U$ the products after one modulation and a common unit scalar have real parts at least $\sqrt k$ times their magnitudes. The modulation and scalar may depend on $u$.

[PartialAlignment.lean](PartialAlignment.lean) proves the following for every normalized complex state, allowing zero sites. The first two rows only require $c=\sum_x|\psi(x)|^4\le137/1625$. The third uses [the joint window](Window.md).

| Shifts $U$ | Level | Conclusion |
|---|---:|---|
| Nonzero shifts on either coordinate axis, 8 shifts | $15/16$ | $P\ge49/625+1/25000$ |
| The two axes and the diagonal, 12 shifts | $5/6$ | $P\ge49/625+1/15625$ |
| The two axes and the diagonal, 12 shifts | $11/16$ | The [three-direction sum](HalfPlane.md) is at least $1/50>12/625$ |

The last statement closes the indicated region of the new sufficient inequality. Its remaining cases must have $M_U(f)<11 B_U/16$ for **every** choice of $f$. The [two-direction separating state](PairWitness.md) rules out a different shortcut that omits the alignment assumption.

## Proof and replay

[Lines.lean](Lines.lean) uses the five cosets of a direction to obtain $\sum_{u\text{ on the direction},u\ne0} B_u\ge L^2/5-1$ with $L=\sum_x |\psi(x)|$. Interpolation gives $L^2\ge24-144c$. For $n=|U|$ and nonnegative $a$, retaining the chosen frequency in each row gives

$$n\sum_{u\in U,v}(r(u,v)-1/25)^2\ge 2ak\left(\sum_{u\in U}B_u\right)^2-n^2(a^2+2a/25).$$

The three rows use $a=7/100,3/50,1/25$ respectively. The first two use the remaining nonnegative terms in the total Weyl sum. These are restricted results on the [original problem](https://arxiv.org/html/2607.07197v1#S4.E59).

```sh
bash replay.sh Energy Shear Bridge ParentData Global Deficit Rows Frame Minimum Variation Extremal Alignment PhaseArc HalfPlane Lines PartialAlignment PartialCheck
```
