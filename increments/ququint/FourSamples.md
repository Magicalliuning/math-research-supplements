# Exact elimination of one continuous orbit phase

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 29 December 2026.

[FourSamples.lean](FourSamples.lean) proves `QuquintCircle.global_three`. The [original universal bound](https://arxiv.org/html/2607.07197v1#S4.E59) holds if and only if the following test succeeds for **every** retained product vector and permitted anchor tuple of [Cycle.md](Cycle.md). The test itself is open.

Pick the linear label $l$ that vanishes on $u$ and equals the other coordinate on the section $x_i=0$. Regard the five anchors as indexed by $j=l(x)$. Choose the anchors at 0 and 1 to be positive real. The other three keep their prescribed magnitudes and arbitrary phases. For $|s|=1$ multiply anchor $j$ by $s^{\eta(j)}$ with $\eta=(0,1,-1,-1,1)$. This acts on the whole reconstructed state by the same row factors. Let $f(s)$ be the resulting sum of the 400 remaining terms.

Compute
$$m=\tfrac12(f(1)+f(-1)),\qquad b=\tfrac12(f(1)-f(-1)),\qquad c=\tfrac12(f(i)-f(-i)).$$
The required test is
$$m-\sqrt{b^2+c^2}\ge 49/625-B,$$
where $B$ is the fixed energy of [Strip.lean](Strip.lean). Thus the inner phase problem is reduced to three independent phases. The vector $q$ still varies.

[Rotation.lean](Rotation.lean) uses $\eta(j)\equiv j^2\pmod5$. The difference of two rectangle exponents is divisible by five and has size at most eight. Hence only modes $0,5,-5$ occur in each squared correlation. [Harmonic.lean](Harmonic.lean) recovers the complete circle from the four values above and attains the minimum by taking a fifth root. Rotating back and restoring a global unit scalar covers every anchor tuple. There is no grid approximation.

The one-frequency argument develops an earlier project calculation on commuting order-five rotations. The contribution here is the formal elimination inside the product-vector parametrization. Compare [the row-phase discussion #2815699](https://lefttosolve.com/api/desk/board?problem=two-ququint-maximal-stabilizer-entropy&since=2815698).

```sh
bash replay.sh Energy Shear Bridge ParentData Global Deficit Rows Frame Minimum Variation Extremal Density Cycle Strip CycleBound Harmonic Rotation FourSamples FourCheck
```
