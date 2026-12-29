# Quadratic concentration bounds from the spacing of posterior counts

Liuning Peng (@Magicalliuning), with OpenAI Codex. 29 December 2026. This result builds on [TommyMaHaoKun's posterior comparisons](https://github.com/TommyMaHaoKun/Quod-Erat-Demonstrandum-ex-Machina/tree/bf5dc86a8bad289c1ca86c504cbbdbe95994c94b/indifference-test-for-berrys-bandit-conjecture/crossing). The high-mean theorem and the matching of observation histories there are prior work. The new part here is a concentration-sensitive bound that retains the separation of the failure count from its reference value.

## Statement

For the [original finite-horizon problem](https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html), write $x,y$ for the prior means, $s,t$ for the concentrations, $n+1$ for the total number of pulls, and suppose $0<s\le t$. All four beta parameters may be arbitrary positive reals.

[Mesh.lean](Mesh.lean) proves that it is optimal to pull the first arm if there are integers $0<A<B$ such that

$$
y\le1-\frac AB\le x,\qquad A(n-2)^2\le4(t+n-1).
$$

There is no restriction to integer prior parameters. The rational number selects a reference point between the means. In particular, if the interval contains $1/2$, the condition becomes $(n-2)^2\le4(t+n-1)$. The checked example `middle_example` has 101 pulls, equal means $1/2$ and concentrations $2308,2309$. At this horizon the displayed bound asks for $t\ge2302$, while the mean-independent bound $4(n-1)^3/27$ in the preceding paper is $143748$.

The theorem `mesh` also allows any real $p\in[y,x]$. Put $u=1-p$ and suppose

$$
A\le Bu\le A+\varepsilon,\quad \varepsilon\ge0,\quad n\varepsilon<2,
\qquad Bu(n-2)^2\le(4-2n\varepsilon)(t+n-1).
$$

Then the first arm is optimal. This includes a one-sided neighborhood of the rational reference point when the concentration inequality is strict.

## Why the integer spacing enters

[Separation.lean](Separation.lean) uses a more general test. Suppose $\delta>0$ satisfies

$$
1\le i,\quad 2i<n,\quad iu<d\le i
\quad\Longrightarrow\quad d-iu\ge\delta
$$

for integer counts $i,d$. It suffices that $u(n-2)^2\le4\delta(t+n-1)$. In the real interval above, $Bd>iA$ gives at least one integer unit. Thus one may take $\delta=(2-n\varepsilon)/(2B)$.

Here is the induction for equal prior means. Compare the two assignments of $s$ and $t$ to identical histories, as in the cited paper. A possible failure of the comparison requires one arm to have $d>iu$ failures in $i$ observations, while the other has $e\le ju$ failures in $j$ observations. Write $h$ for the remaining gap index, so $h+i+j\le n$. If $t+i\ge s+j$, apply induction at the lower index after moving both means to $p$. The larger concentration is now at least $t$. This is why the induction keeps a lower bound on the larger concentration.

Otherwise $i<j$. Comparing the all-success continuations suffices by the matched observations lemma. First replace the second mass $s$ by $t$ in the failure fraction $(su+e)/(s+j+h)$, which can only increase it. After clearing denominators the required comparison follows from

$$
u(j-i)h\le \delta(t+j+h).
$$

Indeed $d\ge iu+\delta$ and $e\le ju$. For the last inequality use $4(j-i)h\le(j+h-1)^2$ and the monotonicity of $z^2/(t+1+z)$ for $z\ge0$, taking $z=j+h-1\le n-2$. The condition on $\delta$ suffices. Coordinate monotonicity then handles unequal prior means.

## Remaining obstruction and provenance

[Narrow.lean](Narrow.lean) proves `remaining_iff`. A failure of the original problem is equivalent to a [bad step](finalstep.md) satisfying two further restrictions. It must have $nu>3$ by the earlier high-mean theorem, and some integer pair $1\le i$, $2i<n$, $iu<d\le i$ must satisfy

$$
4(d-iu)(t+n-1)<u(n-2)^2.
$$

A close count alone is only necessary. The signed gap comparison is still required.

The [reproduction script](prepare.py) downloads the cited [HighMean.lean](https://github.com/TommyMaHaoKun/Quod-Erat-Demonstrandum-ex-Machina/blob/bf5dc86a8bad289c1ca86c504cbbdbe95994c94b/indifference-test-for-berrys-bandit-conjecture/crossing/HighMean.lean) at a pinned commit. It checks its digest, changes the imported exchange lemmas from R1.H1.R1 to the matching R3 declarations and moves the axiom inspection to [Lattice.lean](Lattice.lean). The latter adapts the history induction by keeping the concentrations fixed in the crossing premise. Both the original method and this adaptation carry the source credit. All linked author checks are separate from Left to Solve acceptance. The unrestricted conjecture remains open here.

The adaptation in `Lattice.lean` is distributed under the [Apache License, version 2.0](LICENSE-Lattice.txt).
