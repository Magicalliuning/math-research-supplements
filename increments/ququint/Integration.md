# Which third differences come from one phase field?

Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6), 29 December 2026.

Let $G=\mathbb F_5^2$, with standard generators $e,f$. Use an additive abelian coefficient group $A$ in which multiplication by five is surjective. In particular one may use real angles modulo $2\pi$. For $z:G\to A$ write $\Delta_u z(x)=z(x+u)-z(x)$.

## Exact integration test

[Integration.lean](Integration.lean) proves that $S(x;u,v,w)$ is $\Delta_w\Delta_v\Delta_u z(x)$ for some $z$ if and only if the following three tests hold.

1. The three increments are symmetric.
2. $S(x;u,v,w+t)=S(x;u,v,w)+S(x+w;u,v,t)$.
3. The two periods $P(e,f),P(f,e)$ agree, where $P(i,j)=\sum_{r=0}^4 S(0;i,j,rj)$.

The last test is independent of the first two. [PeriodExample.lean](PeriodExample.lean) gives an explicit construction using the carry on adding two residues modulo five. [GridCheck.lean](GridCheck.lean) specializes it to genuine angles.

## Proof

[IntegrateGrid.lean](IntegrateGrid.lean) integrates a pair of directional increments satisfying the square relation. It first subtracts two constants to kill the two five-step periods. A path along the two axes then gives a potential with the required differences.

For fixed $i$, the first two tests make $C_i(x,y)=S(0;i,x,y)$ a normalized symmetric two-cocycle. [TripleField.lean](TripleField.lean) constructs $b_i$ with

$$b_i(x+y)=b_i(x)+b_i(y)+C_i(x,y).$$

Summing around one cycle gives $P(i,j)=-5b_i(j)$. The third test therefore lets us adjust $b_e$ by a character so that $b_e(f)=b_f(e)$. The two adjusted fields satisfy the square relation. Integrate once more. The resulting third differences agree on the two generators, and the increment law extends the agreement to every shift.

This is a phase compatibility result for the [two-ququint problem](https://arxiv.org/html/2607.07197v1#S4.E59). It is distinct from [the earlier two-copy Gram phase-recovery criterion](https://gist.github.com/Magicalliuning/c1cacba6a1fe4a160b9effc2ec3b5893) and assumes no arithmetic-cohomology or classical entropy theorem.

```sh
bash replay.sh IntegrateGrid TripleField Integration PeriodExample GridCheck
```
