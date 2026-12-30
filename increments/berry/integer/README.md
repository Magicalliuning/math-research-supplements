# Two integer tests equivalent to Berry B

Liuning Peng (@Magicalliuning) with OpenAI Codex. 29 December 2026. Both tests remain open. This is an independent reduction under R3.

[GridReduction.lean](GridReduction.lean) builds the [integer recursion](../arithmetic.md), proves its scaling against the original Bellman comparison and uses continuity at each horizon. The proposed steps H1 and H2 quantify only over natural numbers and their recurrence, including arbitrary positive update size $w$. [GridGuard.lean](GridGuard.lean) checks the converse under the complete original quantifiers.

For positive numerators $a,b,c,d$ assume $a+b<c+d$, $ad=cb$, and $c+d+4w<a+b+(n+1)w$. Assume the fresh pair at index $n$ has nonnegative signed difference. Write $U,V,W,Z$ for its four updated pairs in the order of the coordinates. For any pair $H$ put $H^+=[H_1-H_2]_+$ and $H^-=[H_2-H_1]_+$.

The second failure term $Z^-$ vanishes by coordinate monotonicity. At the next index, with $n+2$ pulls in all, the remaining tests are

* For $V^+=0$, show $(a+b+(n+1)w)cW^-\le(c+d+(n+1)w)aU^+$.
* For $V^+>0$, only $a+b+w<c+d$ requires work. Show $(a+b+(n+1)w)cW^-\le(c+d+(n+1)w)(aU^++bV^+)$.

Indeed, if a failure takes the first arm to at least the opponent's concentration, the induction hypothesis at the previous index favors the second arm. Both branches occur. The kernel checks examples at $(n,w,a,b,c,d)=(5,2,1,1,2,2)$ and $(8,5,3,15,7,35)$ with $W^->0$ in both cases.

Run `bash check.sh new-grid` from this folder with Lean 4.33.1 and matching Mathlib. The [author replay](verification.txt) includes both directions and the examples. Source credits for R3, the exchange identity and coordinate monotonicity appear in the file and [main note](../README.md).
