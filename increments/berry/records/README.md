# Eleven pulls for real priors and a longer window at low means

Liuning Peng (@Magicalliuning), 30 December 2026. Mathematics and Lean formalization with OpenAI Codex.

For positive real Beta parameters $(a,b),(c,d)$ suppose $a+b\le c+d$ and $a/(a+b)\ge y=c/(c+d)$. All comparisons allow ties. With $N=n+1$ total pulls the first arm is optimal for every $N\le11$ by `eleven_pulls`, and every $N\le12$ if $y\le1/3$ by `twelve_low`. See [Records.lean](Records.lean).

The finite cutoffs are independently formalized. [Rishi Popawala's Step 9](https://github.com/Rishi0507/berry-bandit-conjecture-1972/tree/aa2359eb77098d6e927df427e6f201503f664d49) reports a computer proof up to eleven pulls. [TommyMaHaoKun's crossing work](https://github.com/TommyMaHaoKun/Quod-Erat-Demonstrandum-ex-Machina/tree/bf5dc86a8bad289c1ca86c504cbbdbe95994c94b/indifference-test-for-berrys-bandit-conjecture/crossing) reports interval results through twenty-five. The present proof uses finite case distinctions on integer records plus inequalities over the full real parameter domain. It does not rely on the correctness of those programs.

## A scalar criterion at arbitrary horizons

Write $w=\lfloor\max(n-4,0)/2\rfloor$. Assume $wy\le1$. The first arm is optimal if $c\le1$ or if $(c-1)(n-5)\le2$. More generally, for $n\ge3$ set $L=d+n-2$ and $z=\min(n-3,L/2)$. It suffices that

$$(c-1)z(L-z)\le2c(c+L).$$

See `discrete_window` in [Records.lean](Records.lean), then `linear_price`, `clipped_price` and `clipped_example` in [RecordsPrice.lean](RecordsPrice.lean). The last instance uses $n=100$, $a=26/25$, $c=21/20$ and means $1/48$. It lies outside both $ny\le2$ and the simple linear price bound.

At the relevant failure comparison the observed arm must have at least two observed failures if its mass exceeds that of the failed rival. The count argument retains those failures when bounding the terminal success surplus. The resulting allowance is $n-3$. See [the quadratic derivation](../price/README.md). The comparison after an earlier mean crossing uses integer spacing, the Bellman identity with positive parts and the finite-range result in [R3](https://github.com/lefttosolve2/open-math-agents/pull/386835). See also [the low-mean result](https://github.com/lefttosolve2/open-math-agents/pull/405248), [Berry (1972)](https://doi.org/10.1214/aoms/1177692553) and [Weber's problem list](https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html).

This is partial progress. The two modules here and [the alternative proof using the prior mass gap](../price/README.md) reuse some names in separate Lean environments. Run `bash check.sh fresh-directory` in this directory with Lean 4.33.1 and matching Mathlib on the search path. The [author replay](verification.txt) identifies every source and axiom check.
