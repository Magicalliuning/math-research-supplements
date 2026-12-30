# Submodularity of two finite-horizon values

Liuning Peng (@Magicalliuning), with OpenAI Codex. 30 December 2026.

This note concerns the [finite-horizon Bernoulli bandit](https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html) with independent positive real Beta priors. An arm improves when its success parameter increases weakly and its failure parameter decreases weakly, with at least one strict change. For improvements $A\to C$ and $B\to D$, [Substitution.lean](Substitution.lean) proves

$$f(C,D)-f(C,B)\le f(A,D)-f(A,B).$$

This holds for both the optimal value $V_n$ and the value of committing to the first arm through its first failure and playing optimally afterwards. Here $n$ counts all pulls in these two values. The result is proved by induction, including changes of the maximizing action. The mixed cases of the maximum comparison use coordinate monotonicity of the action gap. In the commitment calculation the opponent has a weakly smaller increment in the success continuation than in the failure continuation.

## Sensitivity of the information premium

For an observation from $A$ write $A'$ for its posterior, $x$ for its current mean and $A^+,A^-$ for its success and failure posteriors. Define

$$I_f(A,B)=E[f(A',B)]-f(A,B),\qquad
D_f(A,B)=f(A^+,B)-f(A^-,B).$$

Set $J=D_f(A,B)-D_f(A,D)$. For either value function, $J\ge0$ and

$$-xJ\le I_f(A,D)-I_f(A,B)\le(1-x)J.$$

For $f=V_n$ an explicit upper bound on $J$ is $n\min\{1/(s_A+1),p_D-p_B\}$, where $s_A$ is the mass of $A$ and $p_B,p_D$ are the two opponent means. [Premium.lean](Premium.lean) also checks that the original action advantage with $n+1$ pulls equals $p_A-p_B+I_{V_n}(A,B)-I_{V_n}(B,A)$.

These inequalities quantify the effect of a coordinate improvement. The sign of the difference of premiums at equal means and different prior masses remains unresolved by this argument. See [Berry (1972)](https://doi.org/10.1214/aoms/1177692553) and [Yu (2017)](https://doi.org/10.3150/16-BEJ862) for the problem and related monotonicity results. The Bellman comparisons build on [R3](https://github.com/lefttosolve2/open-math-agents/pull/386835) by JasonZhu314 after TommyMaHaoKun. The commitment identity and Lipschitz bound are from our [earlier proof](../mass/README.md). No claim of priority.

## Replay

Run `bash check.sh new-substitution` in this directory with Lean 4.33.1 and matching Mathlib on the search path. The script uses the pinned [ray proof](../ray/README.md), keeps its formal parameters and compiles the two new modules in the same clean unit after removing local imports. The [author verification](verification.txt) records the independent replay from an empty output directory, including the pinned dependencies and all four axiom checks in the combined unit. This partial result does not by itself close any open Left to Solve step.
