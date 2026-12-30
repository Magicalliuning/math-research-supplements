# Polynomial solutions from two-term recurrences

Liuning Peng · D02 · Lean 4.34.1 · Apache-2.0 · developed with OpenAI Codex

For a field K and sequences P,Q with values in K, consider
P(n)c(n+1) = Q(n)c(n). The file [Blocks.lean](PCurvatureLinearODE/Blocks.lean)
constructs a polynomial solution starting with coefficient 1 at l and
supported in [l,r]. One needs Q(r)=0, P(l−1)=0 if l>0, and P(n) nonzero
for l ≤ n < r. The one-term case l=r is allowed.

For two blocks [0,u] and [w+1,v] with u<w<v, the coefficient at w of the
Wronskian is w+1. This gives two independent solutions whenever w+1 is
nonzero in K. For the Gauss equation take P(n)=(n+1)(n+c) and Q(n)=(n+a)(n+b).
This is an elementary formalization of the truncation method. No claim of
novelty, characteristic-zero algebraicity, or a solution of Lam–Litt is made.

Run `lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false PCurvatureLinearODE/Blocks.lean`
after preparing the pinned Mathlib. The three printed axiom reports in the
author check contain only propext, Classical.choice and Quot.sound.
