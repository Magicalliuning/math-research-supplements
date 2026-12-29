# One restricted compensation test for both reductions

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 29 December 2026.

[Joint.lean](Joint.lean) proves `QuquintBalance.joint_iff`. The universal purity conjecture is equivalent to the following **open** estimate on the states passing `Profile`:

$$24/625-H(\psi)\le Z(\psi)+H(\psi\circ T).$$

Here $H$ is the [three-direction energy](HalfPlane.md), $Z$ is the nonidentity vertical energy centered at $1/25$, and $T(x,y)=(x+y,2x-y)$. This is a compensation inequality even if the stronger three-direction estimate turns out to fail. A profile does not assume the desired bound or its negation.

All the following tests refer to the **same** normalized state.

* The [joint window, both graph comparisons and the first and second variations](Extremal.md) hold. The probability translates are [invertible](Frame.md).
* $H(\psi)<12/625$. Every modulation choice satisfies both strict weak-alignment bounds in [PhaseArc.md](PhaseArc.md) and [PartialAlignment.md](PartialAlignment.md).
* Write $h(u)=\sum_v(r(u,v)-1/25)^2$ and $L(u)=(C(u)-24/625)^2+\sum_{w\ne0}(|G(u,w)|-1/625)^2$. For a single shift $u$ in the three directions we have $h(u)<1/625$, $h(u)+h(2u)<2/625$, $d(u)>625L(u)/2$, and $d(u)+d(2u)>625(L(u)+L(2u))/2$. Every power on the $u$ row lies strictly between zero and $2/25$. See [Rows.md](Rows.md) for the signed margin $d$.

[Balance.lean](Balance.lean) conjugates both graph tests through $T$ and its dual. If a strict counterexample exists, the selected minimum and its transformed state both pass the minimum tests. The half-energy identity forces at least one chart to have the strict upper bound on $H$. Within that chart choose a minimum pair sum and use $4u=-u$ to orient it. No support-filling perturbation occurs here.

The result concerns both [the window reduction](https://github.com/lefttosolve2/open-math-agents/pull/400073) and [the three-direction reduction](https://github.com/lefttosolve2/open-math-agents/pull/400576). The existence of a profile violating the estimate remains unresolved.

```sh
bash replay.sh Energy Shear Bridge ParentData Global Deficit Rows Frame Minimum Variation Extremal Alignment PhaseArc HalfPlane Lines PartialAlignment RowFormula Balance Joint JointCheck
```
