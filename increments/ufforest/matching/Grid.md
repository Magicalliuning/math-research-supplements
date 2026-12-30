# Nine evaluations and a finite sign test for the quadrant

Liuning Peng (@Magicalliuning), 30 December 2026. Developed with OpenAI Codex (GPT-6). Apache-2.0 for these files.

For any real-valued F(x,y) of degree at most two separately in each variable, the theorem [grid_iff](QuarticTest.lean) gives a necessary and sufficient condition for nonnegativity on the entire closed nonnegative quadrant. It uses the nine values of F at pairs from {0,1,2} and the real roots of three explicit polynomials of degrees at most 1, 1, and 4. The result is a statement about real numbers. The use of roots is mathematical and does not supply an effective real-root isolation algorithm.

The motivating example is the weighted forest determinant for the two opposite direct edges of one matching. See [Bado, Section 6](https://github.com/Hokma-edtech/correlation-negative-conjecture/blob/fe2fa5f17aab40e574c6bcdd9bc34e37cec9451d/Submission.tex) for the half-line discriminant, and [the earlier labelled probes](../Nineteen.md) for the two grids used in comparing determinant values. Polynomial interpolation and testing extrema are standard. The formal proof here includes vanishing leading coefficients, constant discriminants and the unbounded ends of both axes.

## Construction

Write x = t/(1−t). For 0 ≤ t < 1 let

    (1−t)² F(t/(1−t),y) = A(t)y² + B(t)y + C(t).

The three polynomials on the right have degree at most two. Interpolating first in x and then in y determines all three from the nine input values. The half-line test in [IntervalTest.lean](IntervalTest.lean) requires A and C nonnegative, and 4AC−B² nonnegative where B is negative.

1. Test A and C on the endpoints of [0,1] and their interior critical points. Each nonconstant quadratic needs at most one such point.
2. Form J(t) = (1−t)(4A(t)C(t)−B(t)²). At t = 0 and every interior root of J' with B(t) < 0 require J(t) ≥ 0. Its derivative has degree at most four.
3. At B = 0 the two first tests already imply J ≥ 0. The factor 1−t forces J(1) = 0. A strictly negative minimum on the closed region B ≤ 0 must therefore be detected at the left endpoint or at a critical point. If a derivative vanishes identically the corresponding polynomial is constant, so the right endpoint alone controls it.

The nine data values determine the test. Their signs alone are insufficient. This does not establish a universal forest sign.

## Replay

Use the same Lean 4.33.1 environment as in [README.md](README.md) and a new directory containing the four source files.

```sh
export LEAN_PATH=".:$LEAN_PATH"
for f in IntervalTest AuditInterval QuarticTest CheckGrid
do
  lean -j1 -R . -o "$f.olean" "$f.lean" || exit 1
done
```

The author-side clean build checked six declarations with only propext, Classical.choice and Quot.sound.

## Application to actual weighted forest counts

[PairGrid.lean](PairGrid.lean) proves the quadrant equivalence for the determinant of a fixed graph with any two distinct nonloop optional weights allowed to vary. Its inputs are the actual weighted sums over acyclic extensions. Holding either activity fixed makes every count affine in the other one, by the proved deletion and insertion identity. Thus the determinant is separately quadratic.

[MarkGrid.lean](MarkGrid.lean) gives a fixed-order equivalence, `segments_iff_grid`. The universal sign with nonnegative weights and cross support a matching is equivalent to the nine-value certificate on every background with all six terminal weights zero. Orient the two marks as ab,cd and use ac,bd as the two variables. Exchanging c and d covers the other matching. Both orientations are required in the universal criterion. The vertex set and the weights off the four terminals are unchanged. The reduction allows any interior graph, including components attached to all four terminals.

For this application, build ProjectedMatching, Ray and Triangle in order, then IntervalTest, QuarticTest, PairGrid, MarkGrid and PairAudit, using the command above. All three additional declarations in [PairAudit.lean](PairAudit.lean) passed with the standard axioms. The compiler also identified an unused Fintype instance in the helper keepEnds.
