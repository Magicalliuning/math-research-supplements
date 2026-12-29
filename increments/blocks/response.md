# Comparing the endpoints of two ordered displacement lists

Liuning Peng, with OpenAI Codex, 29 December 2026.

A step toward a Lean implementation of the [prescribed-sums theorem of Chen, Fu, Wang and Zhou](https://doi.org/10.11650/twjm/1500407887), especially their Algorithm 2.1 and Lemmas 3.2–3.4. The argument below defines a simultaneous assignment by prefix counts. The formal claims refer to the displayed assignment. They do not require identifying its individual edges with every choice in the published algorithm.

## Assignment

There are two copies of the nonnegative positions starting at 0. The first list u contains a nonnegative displacements in increasing order with repetition allowed. The second list v contains b strictly positive displacements, also in nondecreasing order. Entries of u run from the first side to the second, and entries of v run in reverse. For either list, use the first available positions that are not endpoints of the other list, and add the displacements in order. The two sets of arrival positions S and T must agree with these instructions simultaneously.

[Route.lean](Route.lean) proves existence. For a list u of length a with blocked positions T, the number of arrivals at or beyond l is at most w exactly when there is a cut k in [0,l] such that

* a plus the number of blocked positions below k is at most w+k,
* at most w displacements are at least l+1−k.

For strictly positive displacements and l>0 the cut may be taken below l. This delay makes the two successive assignments stabilize one prefix at a time. A uniform bound on their endpoints gives a finite stopping point.

## Monotonicity

Let the new lists be larger by δ entries in total. At every positive threshold assume the forward displacement tail does not shrink and the reverse displacement tail grows by at most δ. Then at every nonnegative threshold, the new forward arrival tail is at least the old one, and the new reverse arrival tail grows by at most δ. [Response.lean](Response.lean) proves these assertions together by induction using the cut formula.

This is an intermediate result. Applying the construction to a finite set of labels still requires controlling virtual labels and reconstructing the subsets.

[Verification](response-verification.txt) uses Lean 4.33.1 with Mathlib. Compile Slots, Route, Response and ResponseCheck in that order, as in the [layer notes](scan.md).
