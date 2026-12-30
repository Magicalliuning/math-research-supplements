# A finite test at fixed order for weighted forest correlations

Liuning Peng (@Magicalliuning), 30 December 2026. Prepared with OpenAI Codex (GPT-6). The four orientations in Fixed.lean build on the author's earlier Antigravity draft. Apache-2.0 for these files.

This develops the incident-direction calculation of [I. O. Bado, Section 3](https://github.com/Hokma-edtech/correlation-negative-conjecture/blob/fe2fa5f17aab40e574c6bcdd9bc34e37cec9451d/Submission.tex). The graph order and all weights outside the two varied pairs stay fixed. This complements the [order-changing series reduction](README.md). No claim of priority is made for the mathematical matching criterion.

Use marks ab and cd on four distinct vertices. Write g = ac and h = ad. The weight of cd is zero. For positive shifts z,r let

    x(t) = (w(g)+z)t − z
    y(t) = (w(h)+r)t − r.

In the determinant Δ from the [weighted count](ProjectedMatching.lean), replace the weights of g,h by x(t),y(t). Call the resulting number D(t). The auxiliary values may use signed weights. They serve only for polynomial identities. The weight vector at the elimination step itself is nonnegative.

## Reduction

* [Ray.lean](Ray.lean) proves a five-value interpolation test even for two arbitrary distinct nonloop pairs. Each count has degree at most two, so the determinant has degree at most four. The two imposed higher differences cancel the cubic and quartic terms. For a quadratic D(t) = A + Bt + Ct², the identity tD(1) − D(t) = (1−t)(Ct−A) gives the desired bound on [0,1] whenever A ≤ 0 and C ≥ 0.
* [Triangle.lean](Triangle.lean) uses actual extensions of a forced set Q missing g,h,cd. Write Z for its weighted count and Z' for the count with cd forced as well. In the graph with the three triangle weights initially zero, the two functions after varying g,h have the form

      Z(x,y)  = N + Px + Q₁y + Sxy
      Z'(x,y) = B + S(x+y).

  Forcing any two triangle edges identifies the same three vertices and allows exactly the same outside choices. Forcing all three makes a cycle. Thus the repeated S is an identity for graphs, with no hypothesis about signs.
* [ThreeValues.lean](ThreeValues.lean) applies this formula twice, first for the empty forced set and then for the other mark ab. The two cubic terms cancel. For every choice of shifts the five-value test is now equivalent to

      D(0) ≤ 0,     D(2) − 2 D(1) + D(0) ≥ 0.

* [Fixed.lean](Fixed.lean) applies the certificate whenever both incident weights are positive. If the starting determinant is strictly negative, take t equal to the larger of z/(w(g)+z) and r/(w(h)+r). Then 0 < t < 1, both weights decrease and one becomes zero. The determinant stays strictly negative. Doing this at each of the four endpoints leaves only a matching across the two marks.

The reduction uses two open inputs. One must supply shifts satisfying the two inequalities for every relevant nonnegative graph. One must also establish the desired sign for all graphs with matching cross support. Bado gives an incident direction using normalized partition data. The existence claim in this particular simple-graph Lean vocabulary has not been verified here.

## Verification

Use Lean 4.33.1 and the Mathlib environment specified in the [replay instructions](README.md). In a fresh copy of this directory run

```sh
export LEAN_PATH=".:$LEAN_PATH"
for f in ProjectedMatching Ray Fixed Inspect Triangle ThreeValues TriAudit
do
  lean -j1 -R . -o "$f.olean" "$f.lean" || exit 1
done
```

[Inspect.lean](Inspect.lean) and [TriAudit.lean](TriAudit.lean) give the axiom reports for these results.
