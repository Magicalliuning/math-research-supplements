# Eight spectral tests for absolute separability of two qutrits

Liuning Peng (Magicalliuning), 28–29 December 2026 UTC. AI disclosure: OpenAI Codex developed the Lean proofs, checked the builds and prepared this exposition. This is a partial formalization of the full problem. The unequal positive two-column branch U117, the U126 all-effect bound and the unequal two-deficit branch U711 are proved here. The eight tests on general spectra have not all been discharged.

## Exact reduction from density matrices

[Mixture.lean](Mixture.lean) states **Qutrit.DensityQuestion** with an arbitrary positive semidefinite complex matrix of trace one on Fin 3 × Fin 3. On the left every global unitary conjugate has positive first partial transpose. On the right every global unitary conjugate has a convex decomposition into at most 81 unit product projectors. Both unitary identities occur in each quantifier. The equivalence with finite conic sums at trace one uses the support reduction in [BaseZ2.lean](../../two-qutrits/lean/BaseZ2.lean).

* **density_eight** is an equivalence between this statement and the eight tests on genuine block-positive witnesses below.
* **density_grid** proves that this statement fails if and only if there exists a GridContact. The parameters may be real and there is no uniform grid bound. **GridContact.density** returns the explicit counterexample V diag(x/Σx) V† from any such certificate. No such certificate is exhibited.

[Physical.lean](Physical.lean) passes between density matrices and orbits. [Hildebrand.lean](Hildebrand.lean) proves both directions of [Roland Hildebrand's Corollary 4, equation (5)](https://arxiv.org/pdf/quant-ph/0502170#page=6) for two qutrits and proves the implication from separability to PPT. See also the existing Lean [sufficiency result in trureturing](https://github.com/the-omega-institute/trureturing/blob/909893afeaf489345ae562d7b914147c1cbecc4e/D5/S3/Quantum/Entanglement/AbsolutePPT/QutritHildebrandSufficiency.lean). This is an independent implementation for these orbit and witness definitions. [Schmidt.lean](Schmidt.lean) handles zero singular values. [PartialRay.lean](PartialRay.lean) constructs the nine eigenvectors of a partially transposed projector. [SchmidtBound.lean](SchmidtBound.lean) proves the two possible middle orderings of its eigenvalues and bounds each partial-transpose eigenvalue by a sorted pairing.

For comparison, [Open Quantum Problem 15 in formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/41f94edbb756c2e95d2d0f6dd96ad4288c98ea31/FormalConjectures/OpenQuantumProblems/15.lean) uses products of local density matrices and partial transposition on the second factor. It includes a general proof of absolute separability implying absolute PPT. Our code uses pure local factors and first partial transposition throughout. It does not import that file.

## Two-phase product test and top-three-eigenvalue lower bounds (`lem:three`)

[TwoPhaseBlock.lean](TwoPhaseBlock.lean) and [ThreeLargest.lean](ThreeLargest.lean) formalize `lem:product-test`, `lem:phase` and `lem:three` of `a22886/low-dim-ASEP-APPT` (commit `8bce4aa18923421a66d54f15960fe44b25f22a13`, `main.tex:475-595` and `checks/constants.py:42-57`), with zero certificates and exact rational comparisons discharged by `norm_num`.

`TwoPhaseBlock.lean` proves **two_phase_product_test**, **rank_le_two_in_span**, **schmidt_rank_two_frame**, **two_qubit_floor**, **phase_avg_three_real**, **two_phase_weighted_test** and **ky_fan_three**. `ThreeLargest.lean` proves, for any trace-1 block-positive Hermitian operator on `ℂ³ ⊗ ℂ³` with ordered eigenvalues `w 0 ≤ … ≤ w 8` (`n = -w 0`),

    three_largest_second_neg : -3 * w 1 ≤ w 6 + w 7 + w 8
    three_largest_380        : 38/100 ≤ n → 3*n - (27/10)*(1 - 2*n)^2 ≤ w 6 + w 7 + w 8
    three_largest_395        : 395/1000 ≤ n → 3*n - (22/10)*(1 - 2*n)^2 ≤ w 6 + w 7 + w 8.

This establishes these top-three-eigenvalue lower bounds only — NOT the full two-qutrit APPT = ASEP conjecture. AI assistants (OpenAI Codex and Antigravity verifier) contributed to formalization, independent clean replay and exposition.

For the exact 77-module dependency closure (including `BaseZ2.lean`, 74 earlier modules in this directory, and the 2 new modules), use `bash replay.sh --three`. The default `replay.sh` appends these 2 modules to the full list (190 modules total). [Verification output](verification.txt) records the independent clean replay of all 77 transitive modules plus a standalone `AuditThree` module with `leanchecker --verbose`; the remaining 113 modules in default `replay.sh` were untouched and not re-run in this pass.

## Zero-certificate fourth-moment inequality (`sec:fourth`)

[FourthWick.lean](FourthWick.lean), [FourthGaussian.lean](FourthGaussian.lean) and [FourthMarginals.lean](FourthMarginals.lean) formalize `sec:fourth` of `a22886/low-dim-ASEP-APPT` (commit `8bce4aa18923421a66d54f15960fe44b25f22a13`): `lem:gaussian`, `lem:gram`, `lem:local` and all four bounds of `thm:fourth`, instantiated on both `Qutrit.Joint.Witness` and `Qutrit.Joint.ContactPair`.

No measure theory is used: `FourthWick.lean` replaces the Gaussian integral with an exact finite 256-point degree-(2,2) complex Wick functional (`expect2`, averaged over 4th-root coordinate phases and a 4-point radial mask) and proves **wick_second**, **pair_eval**, **bi_qform_sq** and **bi_comp_fourth**. `FourthGaussian.lean` proves **svd_fin3**, **unitary_diag_fin3**, **defMat_blockPositive**, **blockPositive_purity_le** and **lem_gaussian**. `FourthMarginals.lean` proves **traceless_quartic_eq**, **lem_gram**, **lem_local_Y_general**, **lem_local_Y_contact**, **thm_fourth_bound1..4**, **witness_gaussian**, **witness_fourth_bound1**, **contactPair_fourth_one_party** and **contactPair_fourth**.

This formalizes the fourth-moment witness/contact backbone only — NOT the full two-qutrit APPT = ASEP conjecture. AI assistants (OpenAI Codex and Antigravity verifier) contributed to formalization, independent clean replay and exposition.

For the exact 109-module dependency closure (including `BaseZ2.lean`, 105 earlier modules in this directory, and the 3 new modules), use `bash replay.sh --fourth`. The default `replay.sh` appends these 3 modules to the full list (188 modules total). [Verification output](verification.txt) records the independent clean replay of all 109 transitive modules plus a standalone `AuditFourth` module with `leanchecker --verbose`; the remaining 79 modules in default `replay.sh` were untouched and not re-run in this pass.

## Full signed (1,7,1) family I − A xx† + B yy†

[RightArc.lean](RightArc.lean), theorems **Qutrit.U171.signed_full_iff** and **Qutrit.U171.signed_full_appt_iff**, closes the full signed (1,7,1) spectral family `(1+B, 1, 1, 1, 1, 1, 1, 1, 1−A)` for all `A ≥ 0` and `0 ≤ B ≤ 2` (equivalently `I − A xx† + B yy†` for arbitrary orthonormal complex vectors `x, y`): it is absolutely PPT if and only if it is absolutely separable, and either holds exactly when

    A + B²/4 ≤ 1.

This proves the signed (1,7,1) family only — NOT the full two-qutrit APPT = ASEP conjecture. Credit to [Pei Li and Bang-Hai Wang, A171](https://zenodo.org/records/25471971), notes `06ae063e` and `8f023a48` (and `derivations-I/05-two-arcs.md`). AI assistants (OpenAI Codex and Antigravity verifier) contributed to formalization, independent clean replay and exposition.

New modules in topological order after `SignedPlan.lean`: [HollowTwo.lean](HollowTwo.lean), [SignedRows.lean](SignedRows.lean), [SignedWeak.lean](SignedWeak.lean), [CompletePair.lean](CompletePair.lean), [SignedLeft.lean](SignedLeft.lean) (left half `0 ≤ B ≤ 1`, **signed_left_iff** / **signed_left_appt_iff** / **signed_left_price**), [RightBoxes.lean](RightBoxes.lean) (exact Bernstein positivity identities), [RightTakagi.lean](RightTakagi.lean) (rank-one-negative selection and 2×2 Takagi turn), [RightEdges.lean](RightEdges.lean) (right-half matrix assembly, **right_made_sep**), and [RightArc.lean](RightArc.lean) (**right_u_lt_bound**, **signed_full_price**, **signed_full_iff**, **signed_full_appt_iff**).

For the exact 142-module dependency closure (including `BaseZ2.lean`, 132 earlier modules in this directory, and the 9 new modules), use `bash replay.sh --u171`. The default `replay.sh` appends these 9 modules to the full list (185 modules total). [Verification output](verification.txt) records the independent clean replay of all 142 transitive modules plus a standalone `AuditU171` module with `leanchecker --verbose`; the other 43 unrelated modules in default `replay.sh` were untouched and not re-run in this pass.

## Scalar allocation for the left half of the signed arc

[SignedPlan.lean](SignedPlan.lean), theorem **Qutrit.U171.plan_all**, proves a simultaneous allocation for 0 ≤ a,u,v ≤ 1 and 0 < b ≤ 1/2. Here a is the weak-row mass, u and v are the two first-row masses after normalization, A = 1−b² and B = 2b. Define

    r₀ = max(A²u,B²v),  r₁ = max(A²(1−u),B²(1−v)).

There exist nonnegative k,l,d,e with k,l ≤ 1−(1−a)A, d+e = 1−aA, kd ≥ a(1−a)r₀ and le ≥ a(1−a)r₁. Either k = l = a or

    (1−k−(1−a)Au)(1−l−(1−a)A(1−u))
      ≥ (1−a)² max(A²u(1−u),B²v(1−v)).

This is a scalar input to the signed perturbation I−Axx†+Byy†. The matrix steps and the right half of the signed arc are separate. Credit to [Pei Li and Bang-Hai Wang, A171](https://zenodo.org/records/25471971), notes 06ae063e and 8f023a48. The wider parameter range requires a new polynomial check. [LeftBoxes.lean](LeftBoxes.lean), [LeftDomains.lean](LeftDomains.lean) and [LeftBudget.lean](LeftBudget.lean) use 14 groups with b² ≤ 1/4. The final change of subinterval is at 2/3. [LeftTransfer.lean](LeftTransfer.lean) and [LeftPhysical.lean](LeftPhysical.lean) use an affine cost between endpoints and convexity of the reciprocal. No external evaluation is part of the proof.

For this dependency closure use `bash replay.sh --left` (13 Mathlib-based modules). Its clean build and replay follow the earlier complete run in verification.txt.

## Complete unequal two-deficit branch U711

[Arc711.lean](Arc711.lean) proves **Qutrit.U711.deficit_iff**, **appt_iff** and **first_seven**. For A ≥ B ≥ 0, the spectrum with seven ones followed by 1−B and 1−A is absolutely PPT if and only if it is absolutely separable, and either holds exactly when

    A + B²/4 ≤ 1.

Equivalently, every feasible spectrum with λ₁ = λ₇ is absolutely separable. This includes a singular endpoint and unequal deficits. It formalizes the closed branch in [Pei Li and Bang-Hai Wang's U711 notes](https://zenodo.org/records/25471971) 571f2938 and 040318c4. The special case A = B was also announced with Lean code by [SuEgg1207 on 20 December 2026](https://isitsolved.com/journal/2612.01697/a-sharp-separability-bound-for-rank-two-subtractions-on-two). This development does not import that code or claim priority.

For a trace-one Hermitian operator nonnegative on complex product vectors, write r ≥ t for its largest and second largest eigenvalues. [TopTwo.lean](TopTwo.lean) gives

    r+t ≤ (1+√2)/2,
    t² ≤ r(1−r)  whenever  t ≤ (√2−1)r.

The first bound is strict for the normalized adjusted witness in the joint-contact reduction. The theorem **top_reduced** retains these bounds in a failure criterion, along with λ₇ < λ₁. The remaining spectra are unresolved.

1. [BalancedPair.lean](BalancedPair.lean) finds a single distinguished row for the two unweighted columns and handles the endpoint row masses a = 0 and a = 1 with explicit orthogonal completions. The active parameter is b = B/2 and the boundary weight is A = 1−b².
2. [FiberBound.lean](FiberBound.lean) takes g to be the squared mass of the two columns on the second retained row, clipped to [1/2,1]. This avoids an operator norm maximization. Bessel's inequality bounds the equal-weight part and the trace bounds the excess on one column. These estimates and the row trace costs supply r₀ ≤ A² and r₀+r₁ ≤ A²+B²g simultaneously.
3. [WeakEdge.lean](WeakEdge.lean) and [DeficitBlocks.lean](DeficitBlocks.lean) pay both weak edges and reconstruct all nine blocks. [ChannelBounds.lean](ChannelBounds.lean) and [ChannelEnergy.lean](ChannelEnergy.lean) use the same g for the upper bound in the Schmidt basis of a single partial-transpose test. [ChannelTest.lean](ChannelTest.lean) combines it with the ordered costs.
4. [RowTransport.lean](RowTransport.lean) and [AdaptRows.lean](AdaptRows.lean) transport the budget on the original factor and the conjugated basis on the partial transpose together. The one-direction selection theorem then gives one common separable decomposition. The proof of the interior of the arc uses the negative-index result by increasing the least spectral entry. Necessity tests the first pencil at (1,B/2,0).

## Selection from single-vector tests

[OneDirection.lean](OneDirection.lean) proves **Qutrit.Ray.selection** for arbitrary finite complex dimension. Let K be a nonempty compact convex set of Hermitian forms. Assume that no member is negative on both vectors of any orthonormal pair. If every unit vector has nonnegative expectation against some member of K, then one member of K is positive semidefinite. The hypotheses include the restriction on orthonormal pairs. Individual feasibility alone is insufficient.

[RayMinimum.lean](RayMinimum.lean) maximizes the common lower bound of the quadratic form over unit vectors. If the best lower bound is negative, two linearly independent minimizers would give two orthogonal negative directions by projection. A test passing the minimizing line then increases the lower bound along a small segment, by a compactness argument. This formalizes the selection step in [Li and Wang, U711, note 571f2938](https://zenodo.org/records/25471971) without eigenvalue derivatives.

[TwoDirections.lean](TwoDirections.lean) supplies the orthonormal-pair restriction by the Hilbert–Schmidt square bound. [ResidualCone.lean](ResidualCone.lean) works with all two-row remainders M between zero and the identity whose embedded subtraction is separable and whose partial transpose is above a fixed lower bound L. This set is compact and convex. If L satisfies the orthonormal-pair restriction, it suffices to realize the outstanding partial-transpose test on each vector separately. A common remainder then follows, and its 2×3 PPT criterion gives separability.

[CostCone.lean](CostCone.lean), [Deficit.lean](Deficit.lean) and [DeficitCone.lean](DeficitCone.lean) specialize the criterion to the two unequal deficits. The theorem **plane_suffices** is conditional on the directional allocations. AdaptRows.lean supplies them.

## Common local row and ordered allocation for the two-deficit branch

These two independent inputs concern the 7,1,1 branch, with two orthogonal unit columns x,y and state I−(1−b²)xx†−2byy†, 0 < b ≤ √2−1. They formalize parts of [Pei Li and Bang-Hai Wang, U711](https://zenodo.org/records/25471971), notes 571f2938 and 040318c4. The full branch uses these inputs and the matrix arguments above. For the equal-deficit endpoint see [SuEgg1207](https://isitsolved.com/journal/2612.01697/a-sharp-separability-bound-for-rank-two-subtractions-on-two). We did not replay that separate formalization.

**One common row.** [BalancedRow.lean](BalancedRow.lean) proves **Qutrit.Neutral.balance**. For two Hilbert–Schmidt orthonormal complex matrices X,Y with three columns and any finite number of rows, there is one unit vector v such that Xv and Yv are orthogonal and have the same squared norm a ∈ [0,1]. Both outputs can be zero. Apply this to the two reshaped columns before weighting them.

The underlying common-zero theorem is [Damm and Faßbender, Proposition 13(a)](https://arxiv.org/pdf/1910.08813#page=11) in dimension three. [Google DeepMind PaperLib](https://github.com/google-deepmind/formal-papers/blob/7f25530861ff70bbdf0eaaf1e2710275dd63c378/PaperLib/Analysis/Matrix/JointNumericalRange.lean) contains the more general joint numerical range convexity theorem. Our proof here is independent. [NeutralPencil.lean](NeutralPencil.lean) takes a singular nontrivial combination of two traceless forms by the intermediate value theorem for the real determinant. Its diagonal form is (d,−d,0). [NeutralComplex.lean](NeutralComplex.lean) maps the real three-space unitarily to coordinates with the first two conjugate, making the singular form vanish. The remaining two real forms are handled by [NeutralReal.lean](NeutralReal.lean), again using a singular combination and then two line segments. This argument also works if the selected combination vanishes identically.

**A single ordered allocation.** [BudgetPhysical.lean](BudgetPhysical.lean) proves **Qutrit.U711.physical**. Write A = 1−b², B = 2b, 0 < a < 1, 1/2 ≤ g ≤ 1. Let two nonnegative costs satisfy r₀ ≤ A² and r₀+r₁ ≤ A²+B²g. There exist

    0 < k₀ ≤ k₁ ≤ 1−(1−a)A,   d₀,d₁ ≥ 0,   d₀+d₁ = 1−aA,
    kᵢdᵢ ≥ a(1−a)rᵢ,
    (1−(1−a)A−k₀)(1−k₁) ≥ (1−a)²B²g(1−g).

The ordering k₀ ≤ k₁ allows transfer from the artificial pair A²,B²g to the actual costs using only the first and total inequalities. Neither r₁ ≤ B²g nor a probability-dependent change of allocations is needed. [BudgetSplit.lean](BudgetSplit.lean) proves the abstract costs lemma. [BudgetParameters.lean](BudgetParameters.lean) and [BudgetInterior.lean](BudgetInterior.lean) verify the two branches, with the latter proving **costs_all**. [BudgetBoxes.lean](BudgetBoxes.lean) expands fourteen polynomial identities in nonnegative bases and [BudgetDomains.lean](BudgetDomains.lean) checks their coverage and interpolation. All identities, signs, changes of variables and positive denominators are checked in Lean without imported numerical results.

Run `bash replay.sh --budget` with Mathlib on LEAN_PATH for these ten modules and their two local prerequisites. These modules also build as part of the full replay.

## A necessary second-moment inequality on exposed faces

Let W be a Hermitian block-positive operator, S its first partial transpose, L and R its partial traces over the second and first subsystems. In arbitrary finite bipartite dimensions, [ExposedBound.lean](ExposedBound.lean) proves **Qutrit.ZeroTest.face_inequality**. For every finite nonnegative sum A of product projectors with Tr(WA) = 0,

    Tr(W² A) + Tr(S² A^Γ) ≤ Tr((L ⊗ R) A).

The formal statements take real parts of the traces. No normalization of A, W or the product vectors is necessary. For earlier work on witness zeros and their Hessians see [Extremal entanglement witnesses](https://arxiv.org/abs/1305.2385). We make no claim of priority for the inequality.

For a product zero a⊗b, [Hessian.lean](Hessian.lean) averages the two opposite perturbations and uses the nonnegative second-order coefficient. [ZeroCross.lean](ZeroCross.lean) tests a complex direction and a quarter-turn of that direction. For arbitrary u,v this bounds

    |⟨u⊗v,W(a⊗b)⟩|² + |⟨u⊗b,W(a⊗v)⟩|²
      ≤ ⟨u⊗b,W(u⊗b)⟩ ⟨a⊗v,W(a⊗v)⟩.

[ZeroSum.lean](ZeroSum.lean) sums over the two coordinate bases. The second squared term gives the norm squared for S at the product with the first factor conjugated. Every positive-weight summand in A is a product zero. The theorem **Qutrit.Joint.coupled** replaces Tr(W² A) by the explicit sum Σ xᵢ wᵢ max(wᵢ,(1−s)wᵢ) at the joint contact below.

## Negative index and ordered completions

[ProductKernel.lean](ProductKernel.lean) formalizes the bipartite upper-bound argument of [K. R. Parthasarathy](https://arxiv.org/abs/quant-ph/0405077). Over any algebraically closed field and positive dimensions m,n, fewer than m+n−1 homogeneous bilinear equations admit a common solution with both factors nonzero. [SegreChain.lean](SegreChain.lean) builds a chain of prime ideals by successively setting row variables and then column variables to zero in the coordinate ring of the Segre cone. [SegreSection.lean](SegreSection.lean) uses Krull's height theorem and the strong Nullstellensatz. A nonzero common zero factors using the two-by-two minors.

[NegativeIndex.lean](NegativeIndex.lean) gives a count of nonnegative coefficients for a block-positive combination of projectors on a spanning family. Applied in an orthonormal eigenbasis this bounds the number of negative eigenvalues by (m−1)(n−1). For two qutrits the fifth smallest root is nonnegative, strictly positive for a strictly block-positive witness. In particular the PB mass L is exactly the sum of the third and fourth negative parts. [FourthGap.lean](FourthGap.lean) proves **restricted_iff**. One may impose the exposed-face inequality and these spectral constraints in the full failure criterion. In a joint contact with four negative roots, λ₃ = λ₄. Otherwise increasing λ₄ to λ₃ preserves both pencils and gives a negative value for the supporting functional.

[FiveTail.lean](FiveTail.lean) proves **completion_with_ppt**. Fix the top four entries and the bottom entry of a nonnegative ordered spectrum. Every ordered completion is APPT and absolutely separable if and only if the completion with its last five entries equal to the bottom entry is absolutely separable. Spectra here are unnormalized, with independent positive rescaling allowed. Increasing the last five entries while preserving order and the top four preserves absolute separability.

[FivePencil.lean](FivePencil.lean) normalizes by the positive bottom entry and writes the first four entries as 1+a,1+b,1+d,1+e. The flat completion is feasible exactly when

    (1+e)a²+b²+d²+abd ≤ 4(1+e).

Thus **scalar_reduction** leaves the whole five-equal-tail problem and the residual tests strictly violating this inequality. Flattening an arbitrary feasible spectrum need not preserve feasibility. These two branches remain to be resolved.

## Joint contact and full-rank separable decomposition

[Exposure.lean](Exposure.lean) proves **Qutrit.Joint.exposure_iff**. Failure of the original density-matrix equivalence is equivalent to the existence of a single joint configuration. It contains an APPT operator R, normalized by its largest eigenvalue, and a trace-one block-positive W in the same frame with eigenvalues oppositely ordered. W detects R. For some 0 < s < 1 let Y be W with each negative eigenvalue multiplied by 1−s. The following constraints all hold simultaneously.

* Y, after division by its trace, is a supporting witness at R with purity strictly below one and strictly negative smallest eigenvalue. It satisfies the active-kernel and prefix conditions. Both partial traces of YR are zero.
* There is a full-rank separable A with (1−s)R ≤ A ≤ R and WA = YR. In particular A commutes with W and Tr(WA) = 0. No assumption that A is diagonal in the specified basis on the kernel of W is needed.
* A normalized product decomposition of A uses at most 81 terms. Every positive-weight product has zero expectation against W. They span the full nine-dimensional space, expressed by requiring every nonzero vector to have nonzero overlap with at least one of them. A zero expectation does not imply W annihilates that product.

**Attribution.** The relative contact with vanishing marginals follows the idea in [a22886/low-dim-ASEP-APPT, §1, Reduction to a contact](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex). Its parameter θ corresponds to s = 2θ/(1+θ) after rescaling. We have not independently verified the rest of that manuscript. See also [Pei Li and Bang-Hai Wang](https://zenodo.org/records/25472047) for local stationarity from a related separable operator on a particular spectral family. The order interval is the projective robustness construction in [Bartosz Regula, equation (3)](https://arxiv.org/pdf/2109.04481#page=2), with the free set taken to be separable states and γ = 1/(1−s). No priority claim is made.

1. [Shrink.lean](Shrink.lean) and [JointCompact.lean](JointCompact.lean) maximize s over all ordered witness and state pairs. For the negative mass N the cut pairing is at least x₉ + (s x₈−(x₁−x₈))N. Retaining s x₈ ≤ x₁−x₈ on the compact search set excludes spurious positive optima at singular spectra.
2. [RayOrder.lean](RayOrder.lean) and [MatrixCut.lean](MatrixCut.lean) lift the spectral action to two matrix inequalities Y ≥ W and Y ≥ (1−s)W. Every ordered eigenvalue of Y dominates the corresponding maximum. This gives an equivalent support condition stable under local congruences. [LocalLift.lean](LocalLift.lean) and [Vanishing.lean](Vanishing.lean) obtain both vanishing partial traces by minimizing real quadratics. There is no differentiation of a matrix absolute value.
3. [Relative.lean](Relative.lean) and [JointContact.lean](JointContact.lean) select a rigid point among the zeros. Subtracting a positive multiple of the negative part is permitted on product tests. This is weaker than strict positivity on every product. The strict grid contact used elsewhere cannot just be assumed to have zero marginals.
4. [SandwichCone.lean](SandwichCone.lean), [SandwichDual.lean](SandwichDual.lean) and [SandwichEquality.lean](SandwichEquality.lean) prove the order-interval equivalence by closed-cone separation. They derive the matrix identity WA = YR by complementary slackness. [Spanning.lean](Spanning.lean) uses the strict lower bound on A to extract a spanning family of product zeros from an actual decomposition.

The converse maps any configuration back to an entangled APPT density matrix by dividing R by its trace. This is a reduction. Existence or impossibility of such configurations remains unresolved here.

For comparison, [Regular, Dutka and Johnston](https://arxiv.org/abs/2612.42279v1) prove an upper bound of two for the absolute Schmidt number of APPT states. Separability would require a bound of one. Their Theorem 6 at ordinary block positivity gives the first two elementary symmetric inequalities, including the purity bound used here.

## Exact rational certificates

The full density-matrix question is equivalent to a universal Boolean test. [RationalFilter.lean](RationalFilter.lean) proves **Qutrit.Exact.verified_all**, **verified_failure** and **verified_density**. A failure exists if and only if some finite rational input q and natural number n make verify q n return true. Every accepted input produces a trace-one APPT state without a product decomposition. Neither the sizes of the rational entries nor the mesh scale have a uniform bound here. This does not decide the universal assertion.

The data comprise nine complex columns with rational real and imaginary parts, and two rational lists of length nine. For nonzero pairwise orthogonal columns vᵢ put hᵢ = vᵢ†vᵢ. The state and witness use **the same columns**, with weights αᵢ and βᵢ respectively. The two spectra in that frame are xᵢ = hᵢαᵢ and wᵢ = hᵢβᵢ. The test includes

* positive squared lengths, orthogonality, a strictly decreasing positive state spectrum and three positive leading minors of each Hildebrand matrix,
* a negative sum Σ xᵢwᵢ and necessary trace, purity and largest-entry bounds,
* nonnegative mixed evaluations of the witness on nearby pairs of mesh product vectors. [RationalMesh.lean](RationalMesh.lean) and [RationalCross.lean](RationalCross.lean) implement these tests exactly, including the boundary of the real sup-norm annulus. Each node is six integers from 0 through 2n. The simple enumeration has up to (2n+1)²⁴ ordered quadruples before filtering, so an exhaustive evaluation can be prohibitive.

**Soundness.** The positive scalar tests imply feasibility by [OpenPencil.lean](OpenPencil.lean). Multilinear interpolation gives nonnegativity on every product. After normalizing each column, the negative pairing persists. The returned state is Σ αᵢvᵢvᵢ† divided by Σ xᵢ, which has rational real and imaginary entries. [RationalState.lean](RationalState.lean) proves this entrywise identity by **output_eq**. **rational_matrix_iff** reduces failure to the existence of an actual two-qutrit density matrix with rational real and imaginary parts, APPT and nonseparable in its given orientation. The unitary frame used in the proof may involve square roots.

**Completeness.** From a strict supporting contact subtract half of the product margin from every witness eigenvalue. This preserves a positive margin and makes the pairing strictly negative. Perturb the state spectrum by a small positive multiple of (20,19,…,12) to open all ordering and pencil constraints. [PolynomialFrame.lean](PolynomialFrame.lean) orthogonalizes the columns without division, fixing every unitary frame. [OpenFailure.lean](OpenFailure.lean) uses compactness on the product annulus to prove that the strict conditions remain true in an open neighbourhood of these parameters. [RationalTrial.lean](RationalTrial.lean) then chooses rational inputs by density. The mixed mesh exists at some finite scale by continuity.

[GaussFrame.lean](GaussFrame.lean), [RationalTests.lean](RationalTests.lean) and [RationalChecker.lean](RationalChecker.lean) transfer the construction to arithmetic on pairs of rationals. The alternative check function starts with arbitrary columns and computes their orthogonalization. [ReadyFrame.lean](ReadyFrame.lean) permits supplying the resulting orthogonal columns directly. Use verify for that representation. No search or external solver is used as a proof. For earlier work on general entanglement-witness search see [Ioannou and Travaglione](https://arxiv.org/abs/quant-ph/0602223). The present statement concerns the entire APPT implication, with no promise gap or fixed grid scale. No priority claim is made.

## A fixed-orientation sign test

[SignProbe.lean](SignProbe.lean) proves **statistics_fail** for 9s+4r = 1 with 0 ≤ s < 2r. On the first two coordinates of each factor take the four-amplitude vectors (1,1,1,1) and (1,1,1,−1), extended by zero. For the states sI + rvv† a diagonal unitary relates the two, preserving the global spectrum, the diagonal and all entry magnitudes. The first state is separable. The second has a negative partial transpose direction of energy 4(s−2r). The first therefore fails absolute PPT as well. The example distinguishes fixed orientations and supplies no counterexample to the main question. It was motivated by testing what a proposed summary of the data preserves. No arithmetic-cohomology or PPT-channel theorem is imported.

## Uniform completion and the two remaining types of failure

[TailSplit.lean](TailSplit.lean) proves **Qutrit.TailSix.density_split** for the full density-matrix question. A failure exists if and only if at least one of these two kinds of certificates exists.

* **TailFailure** uses a genuine trace-one block-positive witness with ordered eigenvalues w. Write m = −w₁, n = −w₂, L = Σᵢ₌₃⁹ max(0,−wᵢ). It requires w₃ < 0, 2mn < L < n and mn/L + mL/n + nL/m > 1.
* **OuterFailure** uses the strict grid contact below on a residual spectrum with λ₄ > λ₉ > 0. Write a = λ₁/λ₉ − 1, b = λ₂/λ₉ − 1, d = λ₃/λ₉ − 1. It requires a² + b² + d² + abd > 4, the earlier strict disk bound and the other conditions in Outside and Residual.

Both retain the necessary PartnerTest described below. The alternatives need not be disjoint. TailFailure.density and GridContact.density give counterexamples in the given frames, conditional on finding certificates. Neither alternative has been ruled out.

The distinction between the third root alone (PA) and the total negative mass after the first two (PB), and the three-increment inequality, come from [Pei Li and Bang-Hai Wang's analytic proof register](https://zenodo.org/records/25471971), note 99d04970. This reduction does not assume a rank bound on the negative subspace. No priority claim is made.

1. [Completions.lean](Completions.lean) proves **all_pencils**. With a ≥ b ≥ d ≥ 0, fix the top three and the bottom entry at 1+a, 1+b, 1+d and 1. Every ordered completion passes both Hildebrand tests if and only if a² + b² + d² + abd ≤ 4.
2. [FlagChoice.lean](FlagChoice.lean) proves that when w₃ < 0 the worst completion sets each remaining entry to 1+d on negative roots and 1 elsewhere. For L ≥ n use the test vector (1,1,(b+d)/2) to give a+((b+d)/2)² ≤ 2, then invoke U126. For L ≤ 2mn the U117 disk suffices.
3. [TailGate.lean](TailGate.lean) proves **uniform_iff**. Absolute separability for every such completion under the determinant inequality is equivalent to the absence of the indicated strict score violation on actual witnesses. A violation gives explicit increments saturating the determinant via selected and the worst completion via flagged.
4. [EffectPairing.lean](EffectPairing.lean) and [UniformEffects.lean](UniformEffects.lean) prove the same universal statement equivalent to separability of I + (a−d)X + (b−d)Y + R for all orthogonal rank-one projections X,Y taken from a unitary frame and every 0 ≤ R ≤ dI. R need not commute with the projections. The proof controls the full negative mass in the trace pairing with R. This is an equivalence of universal assertions. It leaves the tail score inequality to be proved.

## An additional test for the partner spectrum

[TopPencil.lean](TopPencil.lean) applies Hildebrand to the ordered spectrum r−wᵢ for r ≥ w₉. Its two PSD tests hold if and only if the first partial transpose of every orientation of w is bounded above by rI. This gives a necessary scalar test on w. There must exist an ordered partner z of trace one and the same purity, satisfying W333 jointly with w and z₉ ≤ r for every such r. Realizability still requires an actual block-positive witness.

For the first list in MomentLimit below, [PositiveTest.lean](PositiveTest.lean) gives r = 97062/100000 by a positive vector for each real pencil. [CubeTail.lean](CubeTail.lean) bounds the cubic contribution of the other eight entries using (b−t)(t+c)² ≥ 0 for t ≤ b. [PartnerExclusion.lean](PartnerExclusion.lean) proves that **every** possible partner under the new upper bound has third moment less than 91823/100000. This contradicts W333 for the first list. Thus **exclude_first** rules out that entire witness spectrum in all frames. The earlier no_joint only excluded the displayed pair.

## Testing a pair of spectra

[MomentLimit.lean](MomentLimit.lean) gives the two increasing lists

    (−43,−25,−24,28,28,28,28,28,52)/100
    (−21,0,0,0,0,2,15,21,983)/1000.

They satisfy the strict scalar arc and purity tests in ScalarLaws, have the same purity 4837/5000 and pass the W333 inequality together. The first list exceeds the three-root score bound on the six-equal-tail face. [JointLimit.lean](JointLimit.lean) proves **no_joint**. For every orientation of the first list, every eigenvalue of its partial transpose is at most 971/1000. Thus the second list cannot be its partial transpose spectrum. The scalar tests alone allow spurious pairs.

## Cubic estimate for every complex block-positive witness

[Marginal.lean](Marginal.lean) proves **Qutrit.Wick.W333**. For any trace-one Hermitian W nonnegative on all complex product vectors of two qutrits, let P = Tr(W²) and S be the first partial transpose. Then

    Tr(W³) + Tr(S³) ≥ 3P − 73/64 − 3P²/4.

This is the cubic bound of [Pei Li and Bang-Hai Wang, Supplement §S9.2](https://zenodo.org/records/25472047), proof register W333, note ea453ba3. [CubicWitness.lean](CubicWitness.lean) transfers it to the witness spectrum and proves **exclude_sample**. The negative vector in ScalarLimit.lean cannot be the spectrum of any block-positive witness. The theorem remaining_face adds the cubic filter to the six-equal-tail reduction. No claim is made that this filter alone closes that face.

## Branch result on three specified spectral entries

[EffectSpectra.lean](EffectSpectra.lean), theorem **Qutrit.U126.three_values**, gives absolute separability for every feasible spectrum with

    λ₉ > 0,  λ₂ ≤ 2λ₉,  λ₁λ₉ + (λ₂−λ₉)² ≤ 3λ₉².

All intervening entries are allowed subject to the feasibility and ordering assumptions. In particular **curve126** applies whenever λ₂ = λ₃ and λ₄ = λ₉, with no rank assumption. The two inequalities are sufficient for this larger family. No necessity claim for an individual arbitrary spectrum is made.

This formalizes the result of Pei Li and Bang-Hai Wang in [their 21 December 2026 analytic archive](https://zenodo.org/records/25471971), U126-all-effect, entry 37, notes 10839d90, d8246cec and 29b5fea3. For the earlier extreme-point classification see [Nalan Wang, Lin Chen and Zhiwei Song, Table I](https://arxiv.org/pdf/2603.20717#page=10), [Physica Scripta 101 (2026), 315210](https://doi.org/10.1088/1402-4896/ae9148). The classification, the mathematical separability claim and the Lean reconstruction have distinct scopes.

**Prior Lean record.** The same public analytical archive refers to a previous Lean theorem APPT.Arc126Proof.all_effect126_certified in notes 8fbcfe23 and 816a67c0. The former records source digest 4d14d3fae31c7baaba5c6df8575cc37f672374751c94ea6915d266c394d57e6e and an earlier standard-axiom audit. The 14 modules distributed in the companion 04-lean.zip do not include this module. We have not independently replayed that earlier proof. The present construction is an independent Lean reconstruction of their mathematics, with no claim of first formalization.

[TailSix.lean](TailSix.lean) proves the uniform completion criterion. For a ≥ b ≥ 0, fix the largest, second and smallest entries to 1+a, 1+b and 1, respectively. Every ordered completion is feasible and absolutely separable if and only if a+b² ≤ 2. Necessity uses one particular completion with the second increment repeated. No fixed trace is imposed before completing and rescaling the spectrum. The input and conclusion follow Li–Wang's note 10839d90.

## Unequal positive two-column branch

[FullArc.lean](FullArc.lean) proves **Qutrit.U117.last_seven**. Every feasible spectrum satisfying λ₃ = λ₉ is absolutely separable. In particular the two elevated eigenvalues may be unequal. With bottom value one and increments a ≥ b ≥ 0, [arc_feasible](Arc.lean) gives precisely a² + b² ≤ 4. The theorem **two_column_sep** proves directly for arbitrary complex x,y that I + xx† + yy† is separable if ‖xx† + yy†‖²_F ≤ 4. No normalization or orthogonality is imposed on the columns.

The proof formalizes [Pei Li and Bang-Hai Wang's U117 argument](https://zenodo.org/records/25471971). The central sources are 7c9607b1, 858786cc, b98fc8ab and ce9c7402. We use the earlier BaseZ2 development for the two-by-three PPT theorem and local basis operations. [Vidal and Tarrach](https://arxiv.org/abs/quant-ph/9806094), [Kuprel](https://isitsolved.com/journal/2612.01686/absolute-separability-for-singular-spectra-and-a-sharp-two) and [Kocupyr](https://hexagonmath.org/2612.02322v2) cover related endpoints. No priority claim is made. The theorem has no external numerical input.

The theorem **disk** gives 4(m²+n²) ≤ 1 for the negative parts of the two least eigenvalues of any trace-one block-positive witness. The strict-contact version in **outside_after_arc** requires strict inequality and λ₃ > λ₉ for any remaining counterexample. The scalar example from Arc.lean has no block-positive realization by **no_corner**.

## Exact scope

The [Left to Solve problem](https://github.com/lefttosolve2/open-math-agents/blob/0d6b8b3a04986ddcd470e84d5a2814847bc513d3/content/physics/problems/two-qutrit-absolutely-ppt-absolutely-separable.json) specifies [Hildebrand's two spectral tests](https://arxiv.org/abs/quant-ph/0502170). [Qutrit.lean](Qutrit.lean) uses their displayed normalization and zero-based indexing. Frame matrices have columns indexed by Fin 9 and rows by Fin 3 × Fin 3. Both unitary identities are required. Sep is the inductive cone of finite sums of nonnegative multiples of projectors on complex product vectors. The spectral target Problem starts from the two PSD conditions. The density-matrix reduction above now justifies them within the same development.

[Eight.lean](Eight.lean) proves Qutrit.original_iff, Qutrit.eight and Qutrit.eight_exact. The universal implication for all ordered nonnegative unit-trace spectra is equivalent to testing the homogeneous cone on the following families. Indices in this list start at 1.

* The two faces with λ₈ = λ₉ or λ₇ = λ₈.
* Blocks of sizes 213111, 222111, 231111 or 411111, allowing mergers.
* Strict blocks 312111 or 321111 with positive last entry, both pencils singular, and no nonzero direction preserving the first coordinate, ties and both kernels.

One can additionally require rigidity and the two sets of ties in Corner on every family. In each set at least one gap vanishes. Their index sets are {1,7,8} and {2,3,4,5}. The theorem eight_bad preserves the failing eigenbasis. The theorem normalize_bad converts a failure back to trace one. Neither theorem supplies a failing example.

## Credit and proof

The eight families, the invariant 1,8 segment and the rank argument come from Pei Li and Bang-Hai Wang, [Absolute PPT Implies Absolute Separability for Two Qutrits, v0.9.0](https://zenodo.org/records/25472047), §3, Lemma 1 and Theorem 2. Their [companion material](https://zenodo.org/records/25471971) includes a Lean dispatch with a rank premise. This independent formalization proves that bound and works directly with separability in a fixed eigenbasis. No priority claim is made.

1. [Faces.lean](Faces.lean) splits along the 1,8 and 3,5 lines. Both pencils are unchanged. The lines affect disjoint sets of gaps.
2. [Pencil.lean](Pencil.lean) proves two-sided local feasibility by compactness of a unit sphere in a kernel complement.
3. [Directions.lean](Directions.lean) fixes the largest coordinate. At each maximal line endpoint the space of directions strictly decreases in dimension. If separability fails, at least one endpoint still fails. This avoids passing to the closure of the product cone.
4. [Rank.lean](Rank.lean) proves the row dependence for two active kernels and the stronger bound for coincident pencils or a single active kernel. The zero-bottom case belongs to the seventh face.
5. [Eight.lean](Eight.lean) dispatches the remaining cases. The eight-family reduction itself uses only Mathlib. The additional U117 proof reuses BaseZ2 from the [two-eigenvalue project](../../two-qutrits). The authors' large numerical certificate collection is outside these Lean results.

## Finite product decomposition at the singular boundary

[Design.lean](Design.lean) gives a direct complex polynomial construction for a vector v of any norm. For each coordinate pair take its four vectors eᵢ + ω eⱼ with ω in {1, −1, i, −i}. Contract the first index of v against each of these twelve vectors. For each contraction z the three antisymmetric pairs of conjugate coordinates in wedge give a decomposition of ‖z‖²I − zz†. Tensor each term with the sampling projector, swap the two factors and repeat. In pack_pair the two marginal terms cancel. Dividing the 72 product terms by eight yields ‖v‖²I − vv†, with no Schmidt basis needed.

[Singular.lean](Singular.lean) proves absolute separability for every ordered spectrum with 8λ₁ ≤ Σλ. With r = Σλ/8, the coefficient of each complementary projector I − vᵢvᵢ† is r − λᵢ. A feasible spectrum with λ₉ = 0 satisfies this inequality. The theorem residual_iff therefore restricts the remaining eight tests to positive spectra outside this cap, with the rank budget included.

The singular case is known, including results in all bipartite dimensions by [Kuprel](https://isitsolved.com/journal/2612.01686/absolute-separability-for-singular-spectra-and-a-sharp-two) and [Romain Kocupyr](https://hexagonmath.org/2612.02322v2). See also Li–Wang, Supplement §S1. This construction supplies a direct finite decomposition in the same Lean definitions used for the eight tests. No optimal length is claimed.

## Finite mixtures and ordered witness diagonals

[Hull.lean](Hull.lean) proves compactness of the convex hull of the unit product projectors by expressing it as a finite union of images of compact sets, using Carathéodory's bound. For a matrix A of real trace one outside Sep, geometric Hahn–Banach separation gives f(A) < u < f(M) on every unit product projector M. Subtracting u times the real trace gives a linear functional positive on every unit product projector. Evaluation on the nine coordinate product projectors proves its value on the identity is strictly positive. Normalizing gives the exact criterion sep_iff_dual.

[Dual.lean](Dual.lean) proves price_iff. Write pᵢ = F(vᵢvᵢ†) for the diagonal of such a real linear functional F in an orthonormal frame. The remaining test is Σλᵢpᵢ ≥ 0 on Residual for all F nonnegative on complex product projectors and normalized by F(I) = 1. It suffices to take increasing diagonals with sum one, p₁ < 0 and pᵢ ≤ 1. Column permutation and rearrangement justify the ordering. These diagonals are allowed in arbitrary frames. They need not be eigenvalues, and the listed scalar restrictions alone do not characterize them.

## Exact eigenvalue test

[Witness.lean](Witness.lean) constructs a Hermitian representative for every real linear functional on complex matrices, agreeing on the Hermitian subspace. Diagonalization supplies an increasing spectrum w and a unitary frame V. The overlaps between V and any other frame yield a doubly stochastic matrix.

[Spectral.lean](Spectral.lean) then uses Birkhoff's theorem and rearrangement to prove the lower bound on the pairing for every frame and equality in V. The theorem **spectral_eight** proves the spectral version of the Li–Wang eight-test reduction. Test Σλᵢwᵢ ≥ 0 on the eight families for increasing w of sum one, requiring a unitary V with

    Σₖ wₖ |⟨Vₖ, a ⊗ b⟩|² ≥ 0 for every pair of complex three-vectors a and b.

Here Vₖ is column k. The theorem spectral_residual additionally applies the cap, ties and kernel conditions. A negative test would give entanglement in V itself by returns_bad. The converse constructs a negative test from any failure of separability. These are existential implications over real spectra, without a claim to have found a rational counterexample. The remaining eight inequalities are unproved here.

## An explicit witness bound and the purity ball

[Slices.lean](Slices.lean) extends the twelve-vector construction to an indefinite block-positive operator W. For each sampled local vector, contracting W against that vector gives a positive matrix. The skew conjugate-coordinate maps in wedge preserve positivity of the resulting weighted sum of projectors. Consequently the two sums used in pack_pair stay separable after weighting by the possibly signed eigenvalues of W. This proves that Tr(W)I − W is separable. Evaluation against W gives Tr(W²) ≤ Tr(W)².

[Purity.lean](Purity.lean) uses this inequality to exclude the [Gurvits–Barnum ball](https://arxiv.org/abs/quant-ph/0204159) from the feasible counterexample search. In trace-one coordinates write P = Σλᵢ² and Q = Σwᵢ². For a negative pairing the proof yields P > 1/8, 1 − Q < 8(8P − 1), and (wᵢ + 8λᵢ − 1)² < 8(8P − 1) separately for each coordinate. Theorem hard_pair_iff uses those separate tests. The file also formalizes the tangent inequality of Li–Wang with explicit input hypotheses. Their weighted second moment estimate needs additional arguments and is not inferred from the unweighted bound.

## Global supporting contact

[Contact.lean](Contact.lean) proves contact_iff, a primal-to-dual reduction using the scalar identity shift in Li–Wang §4. If a test is negative, minimize its value divided by the spectral sum on the compact feasible section λ₁ = 1. Shift the witness by minus this minimum times the identity and normalize its trace. The resulting operator has a uniform positive margin on unit product vectors, pairs nonnegatively with the full feasible cone and has a zero there. Maximizing the squared norm among its zeros on the section gives a rigid zero. The converse subtracts the positive margin to produce a negative test. Unlike a contact on a single restricted face, this contact supports the full cone. No extremum at a vertex of a polytope is assumed.

## A finite test for the supporting functional

[Prefix.lean](Prefix.lean) proves normal_certificate_iff and certified_iff. They replace global nonnegativity on the feasible cone and the zero pairing at x by the following conditions on two active kernel forms A and B. A form may be used twice when there is only one active pencil. For a kernel vector p with first coordinate one and the corresponding doubled Hildebrand matrix H, use

    A(d) = pᵀ H(d) p / (2 pᵀp).

For some t in [0,1] let R(d) = Σ dᵢwᵢ − (1−t) A(d) − t B(d). The tests are R(1) = 0, R(headᵢ) ≥ 0 and (xᵢ − xᵢ₊₁) R(headᵢ) = 0 for each of the eight proper initial segments. Each head is the indicator of that segment. Thus a strict gap forces equality. The nonnegative prefix conditions also cover directions that open an existing tie.

[Tangent.lean](Tangent.lean) proves local feasibility of a strict inward direction by compactness on the part of the unit sphere where the perturbation is nonpositive. [Interval.lean](Interval.lean) chooses a common mixing coefficient by intersecting scalar bounds. [Normals.lean](Normals.lean) derives the two forms and the directional inequality at a contact. These results implement the normal argument of Li–Wang §4 and Supplement §S3 for the global contact, without an assumed SDP duality theorem.

The existence of a certified contact is equivalent to failure of the problem. The supporting test alone leaves a universal quantifier over complex product vectors. The next reduction replaces that quantifier.

## A finite mesh test for strict block positivity

[Grid.lean](Grid.lean) proves **grid_contact_iff**. Failure is equivalent to existence of a GridContact. Its continuous data are a unitary frame V, increasing real w with sum one, feasible x with largest coordinate one and λ₁ > λ₈, the two kernel forms, their mixing parameter and a positive margin r. It uses the preceding prefix test and an integer n ≥ 2. No claim is made that these data are rational, that a single n suffices, or that a contact has been found.

* [Mesh.lean](Mesh.lean) uses real and imaginary coordinates for each complex three-vector. The mesh consists of points in the six-dimensional cube with coordinates k/n for integers −n ≤ k ≤ n and sup norm between 1/2 and 1. A unit sup-norm point belongs to the convex hull of mesh vertices within 1/n.
* [Interpolate.lean](Interpolate.lean) tests the real part of ⟨c⊗d, (W−rI)(a⊗b)⟩, with W = V diag(w) V†. Take mesh points a,b,c,d with sup distances from a to c and from b to d at most 2/n. Nonnegativity for all such tuples extends by separate real linearity to the needed diagonal values. Testing only a = c and b = d would omit the mixed terms required for interpolation.
* Conversely, if W has a strict product margin, use half of it. The corresponding shifted form is strictly positive on the diagonal over the compact annulus. A uniform neighborhood of the diagonal suffices, so some finite mesh passes.

This is an existence reduction with finite tests at fixed parameters. There is no enumeration of all real inputs here. The mesh does not implement or certify the large numerical archive of Li and Wang.

## Positive projector rays and exclusions

[PhasePairs.lean](PhasePairs.lean), [Orthogonal.lean](Orthogonal.lean) and [PositiveRay.lean](PositiveRay.lean) give a finite construction in the setting of [Vidal and Tarrach, Eq. (41)](https://arxiv.org/abs/quant-ph/9806094). For a unit vector with squared Schmidt coefficients pᵢ the sufficient condition for I + t vv† is t ≥ 0 and t²pᵢpⱼ ≤ 1 whenever i ≠ j. Averaging over two independent fourth roots of unity produces 16 product terms, with a separate positive residual. Scaling by the square roots of max(1, t pᵢ) avoids division by zero for missing Schmidt components. The uniform choice t = 2 always works.

[Inner.lean](Inner.lean) gives −1/2 ≤ wᵢ ≤ 1 for a trace-one block-positive witness, handles a single upward spike, and combines individual bounds. [Gershgorin.lean](Gershgorin.lean) includes the two-qutrit specialization of [Tran's Theorem C](https://arxiv.org/abs/2611.01492). It also supplies an explicit sufficient condition from separate prefix bounds. For gaps gᵢ = λᵢ − λᵢ₊₁ it suffices that λ₉ ≥ Σ cᵢ gᵢ, with

    c = (1/2, 954/1000, 1, 962/1000, 850/1000, 2/3, 399/1000, 0).

[Clipped.lean](Clipped.lean) optimizes a single ray against the ball. Put S = Σλᵢ, E = 8Σλᵢ² − S² and L = 16λ₁ − 3S. Subtract r times (3,1,…,1). The new excess is E − 2Lr + 15r². If L ≥ 0, 11λ₁ < 3S and 15E ≤ L², the choice r = L/15 leaves positive trace and nonpositive excess. The witness argument does not require a separate ordering hypothesis on this remainder. Theorem outside_grid keeps only potential counterexamples failing these tests. The reduction still requires the grid and normal constraints, and does not rule out all contacts.

## Exact boundary of the scalar relaxation

[Relaxed.lean](Relaxed.lean) proves **weak_exact_feasible**. For a feasible x, the following are equivalent.

1. Every increasing real vector w of sum one, squared norm at most one and first coordinate at least −1/2 has nonnegative pairing with x.
2. 15E ≤ max(0,L)², with E and L as above.

For sufficiency use the ball, the positive projector ray and the limiting spike. For necessity the proof constructs an explicit negative vector when the inequality fails. If L ≤ 0, take a radial vector in the trace hyperplane. Otherwise fix w₁ = −1/2 and choose the remaining eight coordinates along the centered tail. The latter construction uses the identity

    15 [8 Σᵢ₌₂⁹ λᵢ² − (S − λ₁)²] − (3S − 11λ₁)² = 15E − L².

The relaxed vectors need not be spectra of block-positive witnesses. This distinguishes the exact boundary of a method from the boundary of absolute separability. Combining a ball with positive projector rays is established prior work. See [linear-map inverse criteria](https://doi.org/10.1088/1361-6633/ae0cfa) and [the convex-hull comparison at (33)](https://arxiv.org/abs/2605.29197). No novelty claim is made for that construction.

[Examples.lean](Examples.lean) checks the two Hildebrand matrices in each example by completing squares. The four-level vector (28,13,11,11,10,10,10,10,10) has S = 113, E = 791, L = 109 and a negative linear budget. It passes the optimized test since L² − 15E = 16. In contrast (7,7,3,3,3,3,3,3,3) has E = 63 and L = 7, so the relaxed test fails. The second example belongs to the known rank-two family with t = 4/3. It provides no counterexample to absolute separability.

## Adding the sharp rank-two constraint

[RankTwo.lean](RankTwo.lean) imports the earlier [BaseZ2.lean](../../two-qutrits/lean/BaseZ2.lean) from this repository. It converts positive tensor products to the finite pure-product cone, using the explicit two-row theorem and rank-two construction. The rank-two threshold has prior work by [Kuprel](https://isitsolved.com/journal/2612.01686/absolute-separability-for-singular-spectra-and-a-sharp-two) and [Romain Kocupyr](https://hexagonmath.org/2612.02322v2). No rank-four or rank-five native calculations are used. This supplies the inequality 1 + √2(wᵢ + wⱼ) ≥ 0 for all distinct indices of a normalized block-positive witness. Theorem actual_vs_relaxed confirms absolute separability of the two-level example above despite failure of WeakPass.

[PairExclusion.lean](PairExclusion.lean) proves a simultaneous test. Subtract s times (3,1,…,1) and t times (1+√2,1+√2,1,…,1) with s,t ≥ 0. Write M = 8√2(λ₁+λ₂) − (1+2√2)S. The sufficient conditions are

    11s + (9+2√2)t < S,
    E − 2sL − 2tM + 15s² + 2(10√2−11)st + (15−4√2)t² ≤ 0.

Theorem three_gain gives an exact comparison for (25,20,10,10,10,10,10,10,10). At s = 2 and t = 7 the conditions hold. This spectrum fails the single-ray relaxation. Its purity excess stays positive after rank-two subtraction alone for every real t. The comparison concerns these methods only.

## The unequal two-column arc

[Arc.lean](Arc.lean) formalizes the equivalence behind U117 in [Li–Wang, Supplement §S22 and the associated proof register](https://zenodo.org/records/25471971). The ordered spectrum (1+a,1+b,1,…,1) with a ≥ b ≥ 0 is feasible precisely for a²+b² ≤ 4. Absolute separability on this whole disk is equivalent to 4(m²+n²) ≤ 1 for every normalized block-positive witness, where m and n are the negative parts of the smallest two eigenvalues. The reduction proves both implications. The proof of the disk inequality is completed in FullArc.lean.

The sorted nine-vector with entries −9/20, −1/4 and seven copies of 17/70 passes the scalar relaxation and every rank-two linear test. Its pairing with the arc at a = 8/5, b = 6/5 equals −1/50. This is a limitation of scalar constraints. FullArc.lean rules out every block-positive realization.

[Angle.lean](Angle.lean) proves the scalar determinant identity and angle bound of the supporting U117 note 858786cc, equation (11), including its zero-pivot case. The input is the scalar geometric inequality in angle_bound. [Weights.lean](Weights.lean) checks the row budget and the final scalar weighted lower bound from ce9c7402, equations (20)–(21). These lemmas alone do not derive their matrix hypotheses or the joint feasibility of the two-row costs.

## Complex angle and cross terms in U117

* [Geometry.lean](Geometry.lean) supplies the angle estimate for actual complex vectors, using perpendicular remainders and the scalar comparison in [MixedAngle.lean](MixedAngle.lean). That file also treats the real bounds of b98fc8ab, including the two separate bounds for a contracted operator.
* [Cross.lean](Cross.lean) proves the endpoint interpolation, the weighted sum and the finite weighted Cauchy inequality. [Payment.lean](Payment.lean) combines them with the row budget and determinant identity. Theorem common_cross is stated for arbitrary finite arrays. In the intended application these are squared moduli and real cross products in two local eigenbases.

The next sections verify the hypotheses on the marked mixed test and the simultaneous feasibility argument. See Li–Wang's notes 7c9607b1, 858786cc, b98fc8ab and ce9c7402 in the [analytical archive](https://zenodo.org/records/25471971).

## Marked matrix element via Gram factors

[GramMark.lean](GramMark.lean) proves the marked entry estimate in U117, equation (18), for arbitrary finite complex matrix sizes. With the original and transposed terms in opposite order let Y = P₀P₁† + V₁V₀†, and assume ‖Pᵢ‖² + ‖Vᵢ‖² = 1 in Frobenius norm for i = 0,1. For marks u,v of Euclidean norm at most one, mixed_mark gives

    |u†Yv|² ≤ (1 − ‖Y‖² + (‖Y†u‖² + ‖Yv‖²)/2)².

The proof uses R = [P₀,V₁] and S = [P₁,V₀], so Y = RS† and ‖R‖²‖S‖² ≤ 1. The matrix RR† − ‖R‖²YY† is positive. Bounding its evaluation on u by its trace gives the first estimate in mark_gram. Swapping R and S gives the other. This proof avoids diagonalizing Y and imposes no restriction on the number of columns of either family.

## Passing from matrices to the weighted arrays

[BasisChange.lean](BasisChange.lean) chooses an orthonormal eigenbasis for each mark independently. It identifies the first, second and joint weighted sums with the two one-sided vector energies and the squared marked matrix element. [MatrixCross.lean](MatrixCross.lean) then proves mixed_cross for the real part of the actual trace pairing, using GramMark and the finite-array estimates. The real part is the quantity occurring in the simultaneous primal and transposed calculation.

The hypothesis hlow in this intermediate lemma is the lower bound 3c²/4 ≤ H for the mixed test. The next steps derive this bound from the two domination conditions.

## Lifting a dominated complex vector

[Control.lean](Control.lean) and [DomLift.lean](DomLift.lean) take arbitrary rectangular complex matrices P,V with ‖P‖²+‖V‖² = 1 and a mark u with uu† ≤ T = PP† + VV†. They give the two-sided quadratic bound and a lift u = Pe + Vf satisfying ‖e‖² + ‖f‖² ≤ 1 and ‖e − P†u‖² ≤ 1 − ‖u‖². The proof first shows that u is orthogonal to the kernel of T, then takes a preimage in its range. No inverse of T is needed.

[Projections.lean](Projections.lean) uses the lift with the residual estimate for the other row to prove both inequalities (14) and their combination (15) from Li–Wang's U117 note b98fc8ab for complex marks. The ordering hypothesis specifies which row has the larger mark.

## Mixed angle and simultaneous cross term

[Contraction.lean](Contraction.lean) uses a Hermitian square root D of I−uu† and proves the operator bound for DP before combining it with the Frobenius bound. [LowerAngle.lean](LowerAngle.lean) proves the mixed angle inequality 3c²/4 ≤ H, including unequal norms and singular cases. Theorem dominated_cross now needs only the two Gram domination hypotheses, trace normalizations and the displayed scalar parameter range. In joint_payment this is combined with the bounds for the two row matrices.

The joint trace inequality is an intermediate estimate in the U117 proof. The following steps derive the input inequalities directly from the perturbation and establish the decomposition. No implication for arbitrary ranks follows just from this inequality.

## Two-column row budgets

[TwoRows.lean](TwoRows.lean) takes complex two-column matrices F,G. Let a,b be the squared norms of their respective second columns and let r be the squared norm in the weak row. Set T = F†F + G†G + diag(0,r). The proof uses ‖T‖² ≤ 4 directly and derives both row norm budgets and the cross Frobenius estimate. It needs no column orthogonality. For r > 0 and a ≥ b > 0, twin_nonnegative proves a simultaneous inequality for the normalized mixed test and arbitrary real row scales s,t, including zero scales.

This is the normalized estimate used on the dual side of U117. The next step passes from unnormalized dual factors to this estimate.

## Arbitrary row scales and ranks

[RankMark.lean](RankMark.lean) converts an arbitrary cost multiplier 0 ≤ N ≤ T to a single mark. For reward vector z, choose u = Nz / √(z†Nz) when the denominator is positive, and u = 0 otherwise. The proof checks uu† ≤ N, exact reward and nonincrease of the penalty. The dual Gram factors themselves are unrestricted in rank.

[Unscaled.lean](Unscaled.lean) proves dual_unscaled without a row normalization assumption. A zero total row mass forces both contributing factors to vanish. For a positive row mass the proof scales the matching row of each factor by the same number and its cost multiplier by the square of that number. This yields the required trace inequality in factor coordinates. The following section proves the corresponding primal feasibility.

## Exact simultaneous primal feasibility

[Primal.lean](Primal.lean) proves **primal_pair** in arbitrary finite local dimension for the joint cost problem of Li–Wang U117, notes 7c9607b1 and 858786cc. With the preceding F,G and T, assume r > 0, a ≥ b > 0, ‖T‖² ≤ 4 and unit z. Let A₀,A₁ denote the first columns of F,G and y₀,y₁ the second columns. Set X = FG†, Kᵢ = r‖yᵢ‖²zz† − yᵢyᵢ†. There exist shared matrices S₀,S₁ such that

* Sᵢ and Sᵢ − Kᵢ are positive semidefinite.
* The two block matrices with diagonal blocks I + AᵢAᵢ† − Sᵢ and respective upper-right blocks X and X† are both positive semidefinite.

[ConeImage.lean](ConeImage.lean) proves a closed-image alternative by minimizing the image norm on a compact cone section. [Feasibility.lean](Feasibility.lean) verifies the kernel condition for this six-block cone. [OperatorDual.lean](OperatorDual.lean) and [Multipliers.lean](Multipliers.lean) extract the positive matrices of the dual inequality. The remaining trace identity is proved by block multiplication, keeping the transpose convention of the first factor.

This is a simultaneous feasibility result for the residual two rows. The final steps handle the weak edges, basis selection and assembly.

## Three compatible PPT edges in a prepared basis

[WeakSplit.lean](WeakSplit.lean) constructs a common split of the budget in the positive metric I − min(1,r) zz†. It requires y₀ and y₁ to be orthogonal for that metric. Its formula uses a saturated rank-one term of the metric and the positive remainder. [StrongPair.lean](StrongPair.lean) covers the residual corner directly for r = 0, r ≥ 1 or b = 0. [ThreeEdges.lean](ThreeEdges.lean) proves edges for every prepared basis, with r ≥ 0, including r = 1 and the degenerate cases. The proof gives three ordinary and transposed positive two-row blocks whose allocations of the last row sum to I + r zz†. The shared-cost theorem handles the remaining interior.

[Assemble.lean](Assemble.lean) uses the previously formalized two-by-three PPT theorem on each edge and verifies all nine block entries of their sum. [Prepare.lean](Prepare.lean) selects the local rotation, proves the two-column Gram identity and transports the decomposition back. [FullArc.lean](FullArc.lean) uses a complex matrix-pencil root to obtain the vanishing row. The column change preserves the sum of outer products even for dependent or nonorthogonal inputs. It then transfers the result to the original ordered-spectrum and finite pure-product definitions.

## All-effect proof and additional comparisons

[AllEffects.lean](AllEffects.lean) proves **all_effects**. For every complex unit vector v, any Hermitian effect 0 ≤ Q ≤ I−vv† and any β ∈ [0,1], the operator I+(2−β²)vv†+βQ belongs to the finite product cone. This includes nonprojectors and zero Schmidt coordinates. A single local basis change makes the rows of v orthogonal. The proof never applies PPT sufficiency to a 3×3 bipartite system.

* [EffectBudget.lean](EffectBudget.lean) proves the six directed budgets. The weights are max(1, 2c/Mᵢ). A tangent bound for the rational function in Mᵢ handles every pair and includes β = 1.
* [EffectCore.lean](EffectCore.lean) and [EffectEdge.lean](EffectEdge.lean) control the centered contraction and use the same diagonal blocks for each edge and its partial transpose.
* [RowDirections.lean](RowDirections.lean) uses the zero operator for the direction of a zero row. [EffectBlocks.lean](EffectBlocks.lean) sums the three PPT edges and the three nonnegative remaining product rows.
* [EffectSpectra.lean](EffectSpectra.lean) selects the negative spectral flag off the least eigenline. For a trace-one block-positive witness with increasing roots w this yields (2−β²)(−w₁) + β Σᵢ₌₂⁹ max(0,−wᵢ) ≤ 1. The full orbit criterion follows by the spectral reduction.

Another [computer-assisted full-spectrum claim from 22 December](https://github.com/a22886/low-dim-ASEP-APPT/tree/8bce4aa18923421a66d54f15960fe44b25f22a13) uses different contact conditions and fourth moments. Its verification log is an author record. Its numerical proof has not been reconstructed here. The two subfamilies above do not settle the full question.

## A remaining three-increment face

For a ≥ b ≥ d ≥ 0 and the spectrum (1+a,1+b,1+d,1,…,1), triple_test gives the exact test a²+b²+d²+abd ≤ 4. Theorem range_failure forces 0 < d < b, 2 < a+b² and a²+b² < 4 in a counterexample, together with a normalized block-positive witness whose third smallest eigenvalue is strictly negative. These are necessary conditions. The joint exclusion of such data would be a stronger result. See the A1116 discussion in the same archive, note 8fbcfe23.

## Exact negative-root test on that face

[NegativeTriple.lean](NegativeTriple.lean) proves **face_gate**. The implication for all feasible spectra with λ₄ = λ₉ is equivalent to the following single test on genuine block-positive witnesses. Let −m,−n,−ℓ be the three smallest roots of a trace-one witness, with m ≥ n ≥ ℓ > 0. When ℓ > 2mn require

    mn/ℓ + mℓ/n + nℓ/m ≤ 1.

This uses the three-root quantities of Li–Wang note 99d04970 (PA). Testing the state pencil at (1,2m,2n) and using the U117 disk bound gives the threshold ℓ > 2mn for a negative pairing. Testing at (n/ℓ,1,n/m) gives the displayed score bound in the other direction. If the score exceeds one, write u = n/ℓ and v = n/m. Then u² < 1+v². The explicit ordered increments

    a = (u²+1−v²)/u,  b = (u²+v²−1)/(uv),  d = (1+v²−u²)/v

saturate the state determinant and give weighted sum am + bn + dℓ equal to the score. Theorem witness_to_counterexample returns a trace-one failure in the very same frame. The hard part is proving the inequality for all genuine witnesses.

[ScalarLimit.lean](ScalarLimit.lean) proves that the estimates from the two arcs and the purity bound are insufficient on their own. The ordered vector (−43,−25,−24,32,32,32,32,32,32)/100 satisfies those scalar bounds strictly and has a negative pairing with a feasible three-increment spectrum. The cubic argument below excludes every block-positive realization of this example.

[CubicScalar.lean](CubicScalar.lean) proves the final scalar step of Li–Wang W333, note ea453ba3. [CubicObstruction.lean](CubicObstruction.lean) proves that the scalar example cannot meet the W333 cubic lower bound with any partner spectrum of the same purity. CubicWitness.lean uses the matrix theorem to discharge that hypothesis.

## Cubic matrix inequality from a finite moment formula

[WickInequality.lean](WickInequality.lean) proves the determinant-contraction inequality of [Li–Wang, Supplement §S9.2](https://zenodo.org/records/25472047), before the separate estimates on the two marginals. Let W be a trace-one Hermitian matrix nonnegative on all complex product vectors, S its first partial transpose, A and B its two marginals and e the real part of Tr(W(A⊗B)). Then

    3e − Tr(A³) − Tr(B³) ≤ Tr(W³) + Tr(S³) − (3 Tr(W²) − 1)/2.

The Lean conclusion uses real parts of traces and an explicit entrywise definition of the joint contraction. [WickThree.lean](WickThree.lean) and [WickFunctional.lean](WickFunctional.lean) replace the Gaussian expectation by independent fourth-root phases on three coordinates. The nonempty supports of sizes three, two and one receive weights 1, 1 and 3 per support. For degree (3,3) this gives the six Wick contractions, including multiplicities. There is no sampling argument.

[WickBlocks.lean](WickBlocks.lean) proves positive semidefiniteness of the slice at every vector and nonnegativity of its averaged determinant. [WickTraces.lean](WickTraces.lean), [WickSums.lean](WickSums.lean) and [WickSwitch.lean](WickSwitch.lean) identify the cyclic trace products and cancel the two mixed terms under exchange of factors. The next step establishes the marginal estimates needed for the W333 bound.

## From the contraction to W333

* [WickEnergy.lean](WickEnergy.lean) uses four phases to control a complementary two-row plane. [WickRow.lean](WickRow.lean) tests an off-diagonal block X against a two-row PPT matrix with cross block −X. The diagonal scales s,t can be chosen whenever st ≥ ‖X‖²_F. The previously formalized 2×3 PPT theorem then bounds the squared Frobenius norm by the product of the two row traces, including zero trace.
* [WickDiagonal.lean](WickDiagonal.lean) combines the plane and row bounds. [WickRotate.lean](WickRotate.lean) passes to an eigenbasis of one marginal while keeping the other marginal fixed, preserving the joint contraction, trace and purity.
* [Marginal.lean](Marginal.lean) orders both marginal spectra, applies the two estimates after exchanging factors and invokes marginal_final. [CubicWitness.lean](CubicWitness.lean) diagonalizes the partial transpose, checks its purity and obtains a necessary inequality solely in the original spectral coordinates.

## Milestone 1: First-six profiles, coverage partition, variance, and row bounds

Nine additional Lean 4.33.1 modules formalize structural sections of the computer-assisted proof framework ([a22886/low-dim-ASEP-APPT](https://github.com/a22886/low-dim-ASEP-APPT/tree/8bce4aa18923421a66d54f15960fe44b25f22a13)), with zero `sorry`, zero `native_decide`, and standard Lean axioms (`[propext, Classical.choice, Quot.sound]`) only:

* [FirstSixChecker.lean](FirstSixChecker.lean) and [FirstSixCert.lean](FirstSixCert.lean) prove `Qutrit.FirstSix.Cert.six_check_of_profile` (`lem:six-check`): all 69 first-six `(two, G)` profiles (3,393 interval/moment boxes) are verified purely by Lean kernel reduction (`rfl`), without `native_decide` or `Lean.ofReduceBool`.
* [CasesCoverage.lean](CasesCoverage.lean) proves `lem:coverage` (`foundLabels_perm_neededLabels`, `firstSix_all72_partition`, `singleProfiles_full_partition`, `doubleProfiles_partition`, `lem_coverage_feasible_residual`): an exact permutation covering all 185 needed residual contact gap-set labels across the 72 first-six cases, singletons `{7}`/`{8}`, 61 single-test profiles, and 63 double-test profiles.
* [SixForms.lean](SixForms.lean) proves `lem:forms` (`forms69_nonneg`, `lem_forms_cofactor`, `lem_forms_H_bound`) and `lem:admissible` (`fixedSix_admissible`, `lem_admissible_weights`), establishing nonnegativity of the 69 quartic/cofactor polynomial forms on conditional block-positive witnesses and admissibility of fixed-six weights.
* [Variance.lean](Variance.lean) proves `lem:variance` (Row 0 of `thm:comparison`): pure-kernel 19-vertex polytope checks (`fixed_vertices_check`, `relaxed_vertices_check`) and the contact-pair variance inequality `lem_variance_contactPair`.
* [SixKernel.lean](SixKernel.lean) and [SixSpikes.lean](SixSpikes.lean) prove `lem:cap`, `lem:product`, `lem:six-kernel` (`lem_six_kernel_7`, `lem_six_kernel_6`, `lem_six_kernel_M`, `lem_six_target_from_eig`, `six_common_to_target`), `lem:remainder`, `lem:spikes`, and `lem:five-gap`.
* [RowBounds.lean](RowBounds.lean) proves Woronowicz 2×3 decomposability (`decomposable_two_three`), the algebraic inequalities of `lem:row` (`lem_row_algebra`), the two-row Schmidt operator lower bound `lem:row-product` (`lem_row_product_lower`), the rank-2 top-sum bound `rank_two_top_sum_le`, and the exclusion of contact gap sets `[7]` and `[7, 8]` (`contact_gapSet_ne_7`, `contact_gapSet_ne_78`).
* [FirstSix.lean](FirstSix.lean) proves `Qutrit.FirstSixAssembly.thm_first`, ruling out all 72 first-six contact profiles (`x 6 = x 7 ∧ x 7 = x 8`) **conditional only on `SixProjectionHyp`** (Row 1 of `thm:projection`, `prefixes.py six`). The full conjecture remains open in this formalization until `SixProjectionHyp` and the remaining sections (`lem:norm-cert`, `thm:comparison`, `thm:single`, `thm:double`, and the remaining projection tables) are discharged.

## Reproduction

Use Lean 4.33.1 and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with its dependencies on LEAN_PATH. Run `bash replay.sh` in this directory in the full repository. The script checks the SHA-256 digest of BaseZ2.lean. Run `bash replay.sh --m1` to build and `leanchecker --verbose`-verify the 167-module transitive closure of the nine Milestone 1 modules (`FirstSixChecker` through `RowBounds`). Run `bash replay.sh --core` to build the 67 standalone modules through WickInequality using only Mathlib and this directory. For just the 25 modules through the prepared-basis decomposition use `bash replay.sh --angles`. The independent seven-module cubic calculation can be replayed with `bash replay.sh --wick`. The script builds each selected module in a fresh output tree and runs leanchecker on each one. [Verification output](verification.txt) records the type and axiom reports from the successful author runs. This is neither an upstream verdict nor an external review.
