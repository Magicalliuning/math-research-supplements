# Two free phases and a quartic test for a fixed product vector

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 29 December 2026.

[TwoPhases.lean](TwoPhases.lean) proves `QuquintCircle.global_two`, an equivalence with the original bound for every normalized complex state. The resulting `Test2` is **open**. The reduction extends our earlier commuting-rotation calculation to the [single product-vector parametrization](Cycle.md) by an explicit circle minimum and a quartic stationary-point criterion. It makes no priority claim for the underlying univariate minimization.

## Remaining variables

Keep every candidate $q$ and direction $u$ of [CycleBound.lean](CycleBound.lean). For the five anchor values indexed by $j=0,1,2,3,4$, keep the prescribed magnitudes and set anchors 0, 1 and 3 to positive real numbers. Only the phases at 2 and 4 remain free. The goal is to prove the test below **for all** such data. The two phases are the inner variables for fixed $q$. No finite list of candidate vectors is asserted.

Let $T=49/625-B$, where $B$ is the energy determined by $q$. Let $f(s,z)$ be the remaining 400-term energy with anchor $j$ multiplied by

$$s^{1+\eta(j-3)}z^{\eta(j)},\qquad \eta=(0,1,-1,-1,1),\qquad |s|=|z|=1.$$

The second rotation $s$ fixes 0 and 1 and acts with exponent one at 3. Together with the first rotation $z$ and a common scalar this covers every anchor phase choice. The [four-sample argument](FourSamples.md) applies separately to both rotations. The evaluations of $f$ needed below form the array $s,z\in\{1,-1,i,-i\}$.

## Check at fixed data

Define $m,b,c$ of a function by the formulas in [FourSamples.md](FourSamples.md), and set

$$A(s)=m(f(s,\cdot))-T,\quad U(s)=b(f(s,\cdot)),\quad V(s)=c(f(s,\cdot)).$$

The inner circle inequality is $A(s)\ge\sqrt{U(s)^2+V(s)^2}$. First check $m(A)\ge\sqrt{b(A)^2+c(A)^2}$ so that squaring is reversible. Each of $A,U,V$ is represented by its triple $p=(a,b,c)$ with value $a+bX+cY$ for $X+iY=s^5$. Write $p,q',r$ for these three triples in order. For each triple define

$$N_p(t)=(a+b)+2ct+(a-b)t^2,\qquad D_p(t)=2c-4bt-2ct^2.$$

Check the squared inequality at $(X,Y)=(-1,0)$. Then check

$$N_p^2-N_{q'}^2-N_r^2\ge0\quad\text{whenever}\quad N_p D_p-N_{q'}D_{q'}-N_rD_r=0$$

for real $t$. This critical polynomial has degree at most four. The formal condition quantifies over its entire real zero set, including the identically zero case. [Quartic.lean](Quartic.lean) proves necessity and sufficiency by attaining the minimum on the circle and using the chart $((1-t^2)/(1+t^2),2t/(1+t^2))$ away from the checked point. [DoubleCircle.lean](DoubleCircle.lean) combines the sign and determinant checks. The proof uses no sampled approximation.

## Replay

```sh
bash replay.sh Energy Shear Bridge ParentData Global Deficit Rows Frame Minimum Variation Extremal Density Cycle Strip CycleBound Harmonic Rotation FourSamples Quartic DoubleCircle TwoPhases TwoCheck
```

See [the statement and attribution](README.md), [the exact parent bridge](Global.md), and [the first direction selection](Rows.md) for dependencies.
