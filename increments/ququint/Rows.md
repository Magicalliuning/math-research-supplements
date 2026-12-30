# A row test from the exact square remainder

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 29 December 2026.

Write $S=\mathbb F_5^2\setminus\{0\}$ and use the $C$ and $c=C(0)$ of [R2](https://github.com/lefttosolve2/open-math-agents/pull/388015). Let $G(u,w)$ be the complex four-point correlation inside the norm defining $E$. Set

$$d(u)=C(u)-\sum_{w\in S}|G(u,w)|,$$

$$R=(c-49/625)^2+2\sum_{u\in S}(C(u)-24/625)^2+
\sum_{u,w\in S}(|G(u,w)|-1/625)^2.$$

[Deficit.lean](Deficit.lean) proves the identity for all normalized complex states

$$P-49/625=R-\frac{2}{625}\sum_{u\in S}d(u).$$

Hence the scalar test $\sum_{u,w\in S}|G(u,w)|\ge 1-c$ would imply $P\ge49/625+R$. This is only a sufficient test. For example $c=1/25$ and $E=0$ already give equality in the original bound with the scalar test failing.

More generally let $M=(625/48)(49/625-P+R)$. Some nonzero $u$ satisfies both $d(u)\ge M$ and $d(u)+d(2u)\ge 2M$. Indeed maximize the pair sum and take the better orientation within the pair, using $4u=-u$ and evenness.

For a strict counterexample $M>0$. Write $r(u,v)=|\langle W_{u,v}\rangle|^2$. For that **same** $u$, [Rows.lean](Rows.lean) proves for every pair of frequencies $v,w$, independently,

$$M\le r(u,v)\le2C(u)-M,$$

$$2M\le r(u,v)+r(2u,w)\le 2(C(u)+C(2u))-2M.$$

These are necessary conditions in **any** coordinates used in the original problem. The second inequality leaves open the possibility of a zero at $2u$. Neither assumes a nonzero lower bound on the coordinates of the state.

The proofs reuse [@longvvy's R2.H1](https://github.com/lefttosolve2/open-math-agents/pull/388642) and its finite Fourier argument. To replay use `bash replay.sh Energy Shear Bridge ParentData Global Deficit Rows RowCheck` in the environment described in README.md.
