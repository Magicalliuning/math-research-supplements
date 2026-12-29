# One strict comparison at a change of optimal action

Liuning Peng (@Magicalliuning), with OpenAI Codex. This is an equivalent remaining problem for [Berry B](README.md). The remaining comparison has not been proved.

In [Frontier.lean](Frontier.lean), `frontier_iff` states that the full original claim holds exactly when there is no `BadStep`. Let $X=(a,b)$ and $Y=(c,d)$ be positive beta priors with common mean $p$ and concentrations $s<t$. Write $X^+,X^-$ for the updates by a single success or failure. With $n=k+1$ pulls *after* the first, a witness must satisfy $G_k(X,Y)\ge0$ and

$$
aG_k(X^+,Y) + b\max(G_k(X^-,Y),0) < aG_k(Y^+,X).
$$

The test uses signed gaps on both success branches. The previous nonnegative gap makes the first success gap nonnegative and the second failure gap nonpositive by coordinate monotonicity. The exchange identity then proves exactly the strict test above, including the case in which the second success gap is nonpositive. Any witness gives a strict violation at index $k+1$. Conversely [the first reduction](Bridge.lean) reduces a failure to equal means and strictly ordered concentrations. With those parameters fixed, descend through negative gaps until the previous one is nonnegative. The zero-index gap vanishes, so this descent terminates.

## Explicit exclusions

The witness must also pass every test in `Remaining`. They involve only arithmetic on the inputs. Write $r$ for the weight in the [original affine bound](README.md) and $U$ for the [two-arm moment](moment.md).

* Both R3 strict inequalities and the strict reverse of the original affine bound must hold.
* The sharper bound must fail, so $r d/(t+1)< b/(s+1)+kU(Y,X^+)$.
* Comparing the two success gaps directly with the moment bounds also forces $\mu(X^+)-p<U(Y^+,X)+kU(Y,X^+)$.
* At $np\le1$ the [uniform concentration bound](uniform.md) forces $5+pt+\min(p,1/7)(t+1)<n$.

No one of these necessary inequalities is a counterexample on its own. The equivalence uses their conjunction with the preceding nonnegative gap and the strict test.
