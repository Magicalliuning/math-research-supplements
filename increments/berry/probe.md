# Equal summaries, opposite optimal decisions after a failure

Liuning Peng (@Magicalliuning), with OpenAI Codex. 29 December 2026. This diagnostic is about sufficient information for a posterior decision. It does not refute Berry's initial decision conjecture.

## What is fixed

For a positive beta prior $A=(a,b)$ define $x=\mu(A)=a/(a+b)$ and $M(A)=ab/((a+b)(a+b+1))$. For two arms $A,B$ use the [two-arm upper bound](moment.md) $U(A,B)=x(1-y)-M(A)M(B)$, where $y=\mu(B)$.

In a separate observation experiment take one independent prior predictive outcome from each arm and reveal them in fixed arm order. The output consists of the two bits themselves. [Moments.lean](Moments.lean) checks positive normalized weights, injectivity of this disclosure, and equality of the two ordered charges using the actual `Protocol.charge` definition from [OpenAI's protocol file](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Protocol.lean). This is a fixed observation experiment. No equality of charges for the complete adaptive policies is asserted.

## Separation for every horizon in a range

Fix an integer $n\ge8$ and any real $0<p\le1/n$. Put $X_s=(ps,(1-p)s)$ and

$$
a=4n,\qquad T=\frac{12n(a+1)}{p},\qquad r=\frac{a(T+1)}{2T-a}.
$$

Consider the two initial states $(X_r,X_T)$ and $(X_a,X_{a+1})$. They satisfy $0<r<a<a+1<T$. Both have $n+1$ pulls available. In both states it is optimal to pull the first arm, by the [linear concentration theorem](linear.md).

They agree in both labelled means, the full law and both disclosure charges of the fixed two-bit experiment, the product $M(A)M(B)$, and the two ordered values $U(A,B), U(B,A)$. Indeed, writing $f(s)=s/(s+1)$ gives $M(X_s)=p(1-p)f(s)$ and $f(r)f(T)=f(a)f(a+1)$.

Now let the same first pull fail, an event of probability $1-p>0$. With $n$ pulls still available, [Probe.lean](Probe.lean) proves

$$
G_{n-1}(X_r^-,X_T)>0,\qquad G_{n-1}(X_a^-,X_{a+1})<0 .
$$

Thus one must repeat the first arm in the first state and switch arms in the second. The sign cannot be determined from the listed summary, even if the horizon and the first action are known. This is a family of positive-real examples, with no upper cutoff on $n$.

## Why the signs differ

In the second state a failure makes the two masses identical, while the first mean becomes strictly lower. Strict coordinate monotonicity resolves all horizons. For the first state [Recovery.lean](Recovery.lean) proves a comparison with a constant $q$ above every reachable mean of the second arm. The Bellman exchange gives $G_m(A,B)\ge\mu(A)-q$ in that range. Keeping the success contribution twice instead gives a strict positive gap for $m\ge2$ when $x=\mu(A)\le q$ and

$$
2x(\mu(A^+)-q)+x-q>0.
$$

[Returning.lean](Returning.lean) takes $q=p+p/(12(r+1))$ after the failure. The chosen $T$ enforces the cap even if all subsequent observations of the rival are successes. The margin is positive because $r\ge16$ and $p\le1/8$.

## What retains enough information

The individual labelled pairs $(\mu(A),M(A))$ and $(\mu(B),M(B))$ do determine the two beta priors. This follows from strict increase of $s/(s+1)$, and is proved in `BerryProbe.determined`. The theorem `BerryProbe.labelled` gives equality of all subsequent action gaps under identical update maps. This distinguishes the individual statistics from their product. The diagnostic uses the charge definition only. It makes no claim that a general entropy inequality was applied or contradicted.

[Reproduction](README.md) includes a pinned protocol input. The adapted definitions preserve the original body from the noncomputable section onward. The import and visibility header were replaced and the section closed for Lean 4.33.1. The source is from [OpenAI, Synthetic Arithmetic Cohomology I, group 387](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/387.md), under the [Apache License 2.0](LICENSE-Protocol.txt). No endorsement by the cited authors is implied.
