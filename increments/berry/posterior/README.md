# Posterior comparison beyond one expected success

Liuning Peng (@Magicalliuning), 30 December 2026. Research, drafting and formalization with OpenAI Codex.

The [original problem](https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html) concerns independent positive real Beta parameters, undiscounted Bernoulli rewards and every finite horizon. The index $h$ counts further pulls after the next action. Write $G_h(A,B)$ for the advantage of starting on arm $A$. For an arm $A=(a,b)$ let $s_A=a+b$, $p_A=a/s_A$, $A^+=(a+1,b)$, $A^-=(a,b+1)$. This work is partial.

## Comparison with one common rival

Fix a reference mean $r\in[0,1]$ and put $e_A=a-rs_A$. [Trial30.lean](Trial30.lean), theorem `BerryBuffer.compare`, proves

$$G_h(C,B)\le G_h(A,B)$$

for $s_A\le s_C$, $e_A=e_C\ge0$ and the three bounds

$$r(h+s_B-s_C)\le2e_C,\qquad rh\le e_C+e_B,\qquad rh\le e_C+1.$$

These conditions allow the order of the two arm means to reverse after a string of failures. In particular, for $X,Y$ both of mean $r$ and $s_X\le s_Y\le s_B$, suppose $B$ has success parameter at least $Y.a+1$. Then `delayed` gives

$$G_h(Y^+,B)\le G_h(X^+,B)\qquad\text{if } r(h+s_B-s_Y+1)\le2.$$

Here the bound reaches two expected successes because the rival also carries an increment in its success parameter. It concerns these particular posterior states. The initial decision at arbitrary concentrations beyond $nr=1$ remains open here.

**Proof.** Apply the signed exchange recursion. Updating the rival or observing a success on the compared arm preserves the three bounds. A failure preserves them while the new centered count is nonnegative. At the first crossing, the new larger-mass posterior has mean below $r$, the rival has mean at least $r$, and the rival has smaller mass. The third bound ensures that the lower mean times the remaining index is at most one. Thus the low-mean theorem makes the positive part on the larger-mass side zero. The comparison holds by induction.

## Relation to the open branches

* `BerryConnect.high_iff` identifies the full original statement with the remaining high side **R3.H2.R1.H2**, using the merged [low theorem by JonRad2001](https://github.com/lefttosolve2/open-math-agents/pull/405248), [R3.H1 by chrisneeley](https://github.com/lefttosolve2/open-math-agents/pull/387127), [R3 by JasonZhu314](https://github.com/lefttosolve2/open-math-agents/pull/386835) and [the earlier threshold reduction](https://github.com/lefttosolve2/open-math-agents/pull/399828).
* `both_steps` verifies equivalence with the conjunction of [qixingyiguan's two R2.H2.R1 steps](https://github.com/lefttosolve2/open-math-agents/pull/379104) using [bigdegenenergy's R2](https://github.com/lefttosolve2/open-math-agents/pull/377570). In the reverse calculation the positive part of the success term can be removed as soon as the rival's success is strictly favorable and the original action comparison is known. `low_budget` treats both possible first-arm failure decisions under the low-mean bound.

The exchange identity and coordinate ordering follow the work of TommyMaHaoKun and JasonZhu314. See the [rare-success argument by PythonProgrammer77](https://gist.github.com/PythonProgrammer77/6cece5a7d8e8d04f57fcdd5776b454e4), [Berry (1972)](https://doi.org/10.1214/aoms/1177692553) and [Zhang and Wu (2023)](https://doi.org/10.3390/math11030733). No claim of priority.

## Replay

Run `bash check.sh new-dir` here with Lean 4.33.1 and matching Mathlib on the search path. The [assembly script](prepare.py) downloads seven public sources by commit and digest. It removes the original challenge placeholder, substitutes its type in the two upstream reduction conclusions, renames the two colliding solution declarations and checks the assembled source hash. All theorems use the original action definitions. [Author replay and axiom checks](verification.txt) are separate from platform review.
