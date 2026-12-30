import WeightedAntitone
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Weighted Complete Mixability for Every Centrally Symmetric Convex Body and Asymmetric Fiber Unification

We generalize the Gaussian matrix-column lift of `proofs/finance-symmetric-body-three-copies.lean`
(PR #386539, equal weights `n = 3`) to **arbitrary triangle-inequality weights**
`w : Fin n → ℝ` with `0 ≤ w i ≤ T` and `∑ i, w i = 2 * T`:

1. **Three-Bucket Partition + Unit-Circle Balance (`exists_unit_circle_balance`)**:
   Every weight vector `w : Fin n → [0, T]` summing to `2 T` partitions into 3 buckets of
   total weight at most `T` each (at most 3 weights exceed `T / 2`; greedily place the rest
   into the minimum bucket). By the Law of Cosines, there exist unit vectors `(c_i, s_i)` on
   the circle `c_i^2 + s_i^2 = 1` such that `∑ w_i c_i = 0` and `∑ w_i s_i = 0`.
2. **All-Angle Rotation-Invariant Positive Lift**:
   Every 2D rotation `(x, y) ↦ (c•x + s•y, -s•x + c•y)` (`c^2 + s^2 = 1`) factors into
   at most 3 volume-preserving shears (or `± id`), preserving both `threeG Q` and `tot v`.
   The rank-one determinant update yields a positive lift for every finite product of strip
   cutoffs, hence for every origin-symmetric closed convex set `K = -K ⊂ V d` (`d ≥ 1`).
3. **Grand Unification Theorems**:
   - `symmetric_weighted_two`: EVERY origin-symmetric convex body `K ⊂ V d` (`d ≥ 1`)
     satisfies `Weighted (uniform volume K) 2 0`.
   - `symmetric_mix`: EVERY centrally symmetric convex body `K ⊂ V d` (`d ≥ 1`) is a
     full `MixBody volume K` (and `Exact n K` for every `n ≥ 2`).
   - `symmetric_cone_mix`, `symmetric_frustum_mix`, `symmetric_monotone_fiber_mix`:
     EVERY cone/pyramid, EVERY frustum, and EVERY monotone concave fiber body (`d ≥ 2`)
     over ANY centrally symmetric convex body `B` is a full `MixBody` — yielding brand-new
     asymmetric all-dimension corollaries for cross-polytopes (`l1_ball_mix`,
     `l1_ball_cone_mix`, `l1_ball_dome_mix`) and arbitrary difference bodies `A - A`
     (`difference_body_mix`, `difference_body_cone_mix`).
-/

noncomputable section

open MeasureTheory Matrix Set Filter Topology
open OMA.S_finance_convex_body_complete_mixability
open scoped ENNReal Pointwise RealInnerProductSpace MatrixOrder

namespace Wang.Symmetric

/-! ## Section 1: Three-Bucket Partition and Unit-Circle Balance -/

private lemma exists_three_circle_balance {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : c ≤ a + b) (hac : b ≤ a + c) (hbc : a ≤ b + c) :
    ∃ cx cy : Fin 3 → ℝ,
      (∀ k, (cx k) ^ 2 + (cy k) ^ 2 = 1) ∧
      a * cx 0 + b * cx 1 + c * cx 2 = 0 ∧
      a * cy 0 + b * cy 1 + c * cy 2 = 0 := by
  by_cases ha0 : a = 0
  · have hbc_eq : b = c := by linarith
    refine ⟨![1, 1, -1], ![0, 0, 0], ?_, ?_, ?_⟩
    · intro k; fin_cases k <;> norm_num
    · simp [ha0, hbc_eq]
    · simp
  by_cases hb0 : b = 0
  · have hac_eq : a = c := by linarith
    refine ⟨![1, 1, -1], ![0, 0, 0], ?_, ?_, ?_⟩
    · intro k; fin_cases k <;> norm_num
    · simp [hb0, hac_eq]
    · simp
  by_cases hc0 : c = 0
  · have hab_eq : a = b := by linarith
    refine ⟨![1, -1, 1], ![0, 0, 0], ?_, ?_, ?_⟩
    · intro k; fin_cases k <;> norm_num
    · simp [hc0, hab_eq]
    · simp
  have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  let c2 : ℝ := (c ^ 2 - a ^ 2 - b ^ 2) / (2 * a * b)
  let c3 : ℝ := (b ^ 2 - a ^ 2 - c ^ 2) / (2 * a * c)
  have hc2_sq : c2 ^ 2 ≤ 1 := by
    have hden : 0 < (2 * a * b) ^ 2 := by positivity
    rw [show c2 ^ 2 = (c ^ 2 - a ^ 2 - b ^ 2) ^ 2 / (2 * a * b) ^ 2 by dsimp only [c2]; ring,
      div_le_one hden]
    have hfac : (2 * a * b) ^ 2 - (c ^ 2 - a ^ 2 - b ^ 2) ^ 2 =
        (a + b + c) * (a + b - c) * (a + c - b) * (b + c - a) := by ring
    have hnn : 0 ≤ (a + b + c) * (a + b - c) * (a + c - b) * (b + c - a) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
    linarith
  let s2 : ℝ := Real.sqrt (1 - c2 ^ 2)
  let s3 : ℝ := -(b / c) * s2
  have hs2_sq : s2 ^ 2 = 1 - c2 ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hc2_sq)
  refine ⟨![1, c2, c3], ![0, s2, s3], ?_, ?_, ?_⟩
  · intro k
    fin_cases k
    · norm_num
    · change c2 ^ 2 + s2 ^ 2 = 1; linarith [hs2_sq]
    · change c3 ^ 2 + s3 ^ 2 = 1
      have h1 : s3 ^ 2 = (b / c) ^ 2 * (1 - c2 ^ 2) := by
        dsimp only [s3]; rw [mul_pow, neg_sq, hs2_sq]
      rw [h1]
      dsimp only [c2, c3]
      field_simp [hap.ne', hbp.ne', hcp.ne']
      ring
  · change a * 1 + b * c2 + c * c3 = 0
    dsimp only [c2, c3]
    field_simp [hap.ne', hbp.ne', hcp.ne']
    ring
  · change a * 0 + b * s2 + c * s3 = 0
    dsimp only [s3]
    field_simp [hcp.ne']
    ring

private lemma exists_three_bucket {n : ℕ} (w : Fin n → ℝ) {T : ℝ}
    (hT : 0 < T) (hw : ∀ i, w i ∈ Icc (0 : ℝ) T) (hsum : ∑ i, w i = 2 * T) :
    ∃ b : Fin n → Fin 3, ∀ k : Fin 3,
      ∑ i ∈ Finset.univ.filter (fun i => b i = k), w i ≤ T := by
  classical
  let Big : Finset (Fin n) := Finset.univ.filter fun i => T / 2 < w i
  let Small : Finset (Fin n) := Finset.univ.filter fun i => w i ≤ T / 2
  have hBig_card : Big.card ≤ 3 := by
    by_contra hgt
    have h4 : (4 : ℝ) ≤ (Big.card : ℝ) := by exact_mod_cast (show 4 ≤ Big.card by omega)
    have h1 : (Big.card : ℝ) * (T / 2) < ∑ i ∈ Big, w i := by
      have hne : Big.Nonempty := Finset.card_pos.mp (by omega)
      have hlt := Finset.sum_lt_sum_of_nonempty hne fun i hi => (Finset.mem_filter.mp hi).2
      simpa only [Finset.sum_const, nsmul_eq_mul] using hlt
    have h2 : ∑ i ∈ Big, w i ≤ ∑ i : Fin n, w i :=
      Finset.sum_le_univ_sum_of_nonneg fun i => (hw i).1
    nlinarith
  -- Inductively assign every subset `S ⊆ Small` on top of `Big`.
  have hstep : ∀ S : Finset (Fin n), S ⊆ Small →
      ∃ b : Fin n → Fin 3, ∀ k : Fin 3,
        ∑ i ∈ (Big ∪ S).filter (fun i => b i = k), w i ≤ T := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.union_empty]
      let e := Big.equivFin
      let b : Fin n → Fin 3 := fun i =>
        if hi : i ∈ Big then ⟨(e ⟨i, hi⟩).1, lt_of_lt_of_le (e ⟨i, hi⟩).2 hBig_card⟩ else 0
      refine ⟨b, fun k => ?_⟩
      have hsub : ∀ x ∈ Big.filter (fun i => b i = k), ∀ y ∈ Big.filter (fun i => b i = k), x = y := by
        intro x hx y hy
        obtain ⟨hxB, hxk⟩ := Finset.mem_filter.mp hx
        obtain ⟨hyB, hyk⟩ := Finset.mem_filter.mp hy
        have h1 : b x = b y := hxk.trans hyk.symm
        dsimp only [b] at h1
        rw [dif_pos hxB, dif_pos hyB] at h1
        have hval : (e ⟨x, hxB⟩).1 = (e ⟨y, hyB⟩).1 := congrArg (Fin.val (n := 3)) h1
        exact congrArg Subtype.val (e.injective (Fin.ext hval))
      by_cases hne : (Big.filter fun i => b i = k).Nonempty
      · obtain ⟨y, hy⟩ := hne
        have heq : Big.filter (fun i => b i = k) = {y} :=
          Finset.eq_singleton_iff_unique_mem.mpr ⟨hy, fun z hz => hsub z hz y hy⟩
        rw [heq, Finset.sum_singleton]
        exact (hw y).2
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        exact hT.le
    | @insert x S hxS ih =>
      intro hsub
      have hSsub : S ⊆ Small := (Finset.subset_insert x S).trans hsub
      have hxSmall : x ∈ Small := hsub (Finset.mem_insert_self x S)
      have hx_le : w x ≤ T / 2 := (Finset.mem_filter.mp hxSmall).2
      have hx_notBig : x ∉ Big := by
        intro hxb
        have := (Finset.mem_filter.mp hxb).2
        linarith
      have hx_notU : x ∉ Big ∪ S := by
        simp [hx_notBig, hxS]
      obtain ⟨b, hb⟩ := ih hSsub
      let bucketSum (k : Fin 3) : ℝ := ∑ i ∈ (Big ∪ S).filter (fun i => b i = k), w i
      obtain ⟨k₀, _, hk₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 3)) bucketSum
        Finset.univ_nonempty
      have htot_le : bucketSum 0 + bucketSum 1 + bucketSum 2 + w x ≤ 2 * T := by
        have hpart : ∑ k : Fin 3, bucketSum k = ∑ i ∈ Big ∪ S, w i := by
          dsimp only [bucketSum]
          rw [← Finset.sum_fiberwise_of_maps_to (g := b) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        have h3 : bucketSum 0 + bucketSum 1 + bucketSum 2 = ∑ k : Fin 3, bucketSum k := by
          rw [Fin.sum_univ_three]
        have hins : ∑ i ∈ insert x (Big ∪ S), w i = w x + ∑ i ∈ Big ∪ S, w i :=
          Finset.sum_insert hx_notU
        have hle_univ : ∑ i ∈ insert x (Big ∪ S), w i ≤ ∑ i : Fin n, w i :=
          Finset.sum_le_univ_sum_of_nonneg fun i => (hw i).1
        linarith
      have hmin_le : 3 * bucketSum k₀ + w x ≤ 2 * T := by
        have h0 := hk₀ 0 (Finset.mem_univ 0)
        have h1 := hk₀ 1 (Finset.mem_univ 1)
        have h2 := hk₀ 2 (Finset.mem_univ 2)
        linarith
      let b' : Fin n → Fin 3 := fun i => if i = x then k₀ else b i
      refine ⟨b', fun k => ?_⟩
      have hU : Big ∪ insert x S = insert x (Big ∪ S) := by ext i; simp
      rw [hU]
      have hfilt_eq (k' : Fin 3) : (Big ∪ S).filter (fun i => b' i = k') =
          (Big ∪ S).filter (fun i => b i = k') := by
        refine Finset.filter_congr fun i hi => ?_
        have hne : i ≠ x := fun heq => hx_notU (heq ▸ hi)
        simp [b', hne]
      rw [Finset.filter_insert]
      by_cases hk : k = k₀
      · subst hk
        simp only [b', ↓reduceIte]
        rw [Finset.sum_insert (fun hx' => hx_notU (Finset.mem_filter.mp hx').1), hfilt_eq k]
        change w x + bucketSum k ≤ T
        linarith
      · have hne : b' x ≠ k := by simp [b', Ne.symm hk]
        rw [if_neg hne, hfilt_eq k]
        exact hb k
  obtain ⟨b, hb⟩ := hstep Small Subset.rfl
  refine ⟨b, fun k => ?_⟩
  have huniv : Big ∪ Small = Finset.univ := by
    ext i
    simp only [Big, Small, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_ge (T / 2) (w i) |>.imp id id |>.symm |> fun h => by
      rcases le_or_gt (w i) (T / 2) with h1 | h2
      · exact Or.inr h1
      · exact Or.inl h2
  rw [← huniv]
  exact hb k

private lemma exists_unit_circle_balance {n : ℕ} (w : Fin n → ℝ) {T : ℝ}
    (hT : 0 < T) (hw : ∀ i, w i ∈ Icc (0 : ℝ) T) (hsum : ∑ i, w i = 2 * T) :
    ∃ cx cy : Fin n → ℝ,
      (∀ i, (cx i) ^ 2 + (cy i) ^ 2 = 1) ∧
      (∑ i, w i * cx i = 0) ∧
      (∑ i, w i * cy i = 0) := by
  classical
  obtain ⟨b, hb⟩ := exists_three_bucket w hT hw hsum
  let W (k : Fin 3) : ℝ := ∑ i ∈ Finset.univ.filter (fun i => b i = k), w i
  have hW_nn (k : Fin 3) : 0 ≤ W k := Finset.sum_nonneg fun i _ => (hw i).1
  have hW_sum : W 0 + W 1 + W 2 = 2 * T := by
    have h := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := b) (f := w) (fun _ _ => Finset.mem_univ _)
    rw [Fin.sum_univ_three] at h
    exact h.trans hsum
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2
  obtain ⟨cx3, cy3, hnorm, hsumx, hsumy⟩ := exists_three_circle_balance
    (hW_nn 0) (hW_nn 1) (hW_nn 2) (by linarith) (by linarith) (by linarith)
  refine ⟨fun i => cx3 (b i), fun i => cy3 (b i), fun i => hnorm (b i), ?_, ?_⟩
  · have h := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := b) (f := fun i => w i * cx3 (b i)) (fun _ _ => Finset.mem_univ _)).symm
    rw [h, Fin.sum_univ_three]
    have hrow (k : Fin 3) : ∑ i ∈ Finset.univ.filter (fun i => b i = k), w i * cx3 (b i) =
        W k * cx3 k := by
      have : ∑ i ∈ Finset.univ.filter (fun i => b i = k), w i * cx3 (b i) =
          ∑ i ∈ Finset.univ.filter (fun i => b i = k), w i * cx3 k :=
        Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      rw [this, ← Finset.sum_mul]
    rw [hrow 0, hrow 1, hrow 2]
    exact hsumx
  · have h := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := b) (f := fun i => w i * cy3 (b i)) (fun _ _ => Finset.mem_univ _)).symm
    rw [h, Fin.sum_univ_three]
    have hrow (k : Fin 3) : ∑ i ∈ Finset.univ.filter (fun i => b i = k), w i * cy3 (b i) =
        W k * cy3 k := by
      have : ∑ i ∈ Finset.univ.filter (fun i => b i = k), w i * cy3 (b i) =
          ∑ i ∈ Finset.univ.filter (fun i => b i = k), w i * cy3 k :=
        Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      rw [this, ← Finset.sum_mul]
    rw [hrow 0, hrow 1, hrow 2]
    exact hsumy

/-! ## Section 2: All-Angle Rotation-Invariant Gaussian Matrix-Column Lift -/

section GaussianLift

variable {d : ℕ}

private abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
private abbrev Col (d : ℕ) := Fin d → ℝ
private abbrev Three (d : ℕ) := (V d × V d) × V d

private def rankOne (v : Col d) : Mat d := vecMulVec v v
private def coord (v : Col d) (x : V d) : ℝ := v ⬝ᵥ x.ofLp
private def quad (Q : Mat d) (x : V d) : ℝ := x.ofLp ⬝ᵥ Q *ᵥ x.ofLp
private def gauss (Q : Mat d) (x : V d) : ℝ := Real.exp (-quad Q x)

private lemma rank_psd (v : Col d) : (rankOne v).PosSemidef := by
  simpa [rankOne] using Matrix.posSemidef_vecMulVec_self_star v

private lemma pd_update {Q : Mat d} (hQ : Q.PosDef) (v : Col d) {t : ℝ} (ht : 0 ≤ t) :
    (Q + t • rankOne v).PosDef := hQ.add_posSemidef ((rank_psd v).smul ht)

private lemma rank_eq (v : Col d) :
    rankOne v = replicateCol Unit v * replicateRow Unit v := by
  ext i j
  simp [rankOne, vecMulVec_apply, Matrix.mul_apply]

private lemma det_update {Q : Mat d} (hQ : Q.PosDef) (v : Col d) (t : ℝ) :
    (Q + t • rankOne v).det = Q.det + t * ((Q + rankOne v).det - Q.det) := by
  have hu : IsUnit Q.det := isUnit_iff_ne_zero.mpr (ne_of_gt hQ.det_pos)
  have he : t • rankOne v = (replicateCol Unit (t • v)) * replicateRow Unit v := by
    ext i j
    simp [rankOne, vecMulVec_apply, Matrix.mul_apply, mul_assoc]
  have hc : replicateCol Unit (t • v) = t • replicateCol Unit v := by
    ext i j; rfl
  rw [he, rank_eq, det_add_replicateCol_mul_replicateRow hu,
    det_add_replicateCol_mul_replicateRow hu, hc, Matrix.mul_smul,
    det_unique (n := Unit), det_unique (n := Unit)]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
  ring

private lemma quad_update (Q : Mat d) (v : Col d) (t : ℝ) (x : V d) :
    quad (Q + t • rankOne v) x = quad Q x + t * (coord v x) ^ 2 := by
  rw [quad, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have he : rankOne v *ᵥ x.ofLp = coord v x • v := by
    ext i
    simp only [rankOne, mulVec, dotProduct, vecMulVec_apply, coord, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [he, dotProduct_smul, smul_eq_mul, dotProduct_comm x.ofLp v]
  simp [quad, coord, pow_two]

private lemma quad_gram (B : Mat d) (x : V d) :
    quad (Bᵀ * B) x = ‖(Matrix.toLpLin 2 2 B) x‖ ^ 2 := by
  rw [quad, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply]
  simp

private lemma quad_eye (x : V d) : quad (1 : Mat d) x = ‖x‖ ^ 2 := by
  rw [quad, one_mulVec, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp

private lemma quad_smul (a : ℝ) (Q : Mat d) (x : V d) :
    quad (a • Q) x = a * quad Q x := by
  rw [quad, smul_mulVec, dotProduct_smul, smul_eq_mul, quad]

private lemma gram {Q : Mat d} (hQ : Q.PosDef) :
    ∃ B : Mat d, Q = Bᵀ * B ∧ B.det ≠ 0 := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ.posSemidef.nonneg
  have he : Q = Bᵀ * B := by simpa [Matrix.star_eq_conjTranspose] using hB
  refine ⟨B, he, fun hz => ?_⟩
  have hd := hQ.det_pos
  rw [he, det_mul, hz, mul_zero] at hd
  exact lt_irrefl _ hd

private def scaleConst (d : ℕ) : ℝ := (∫ x : V d, Real.exp (-(‖x‖ ^ 2))) ^ 2

private lemma integral_std_pos (d : ℕ) :
    0 < ∫ x : V d, Real.exp (-(‖x‖ ^ 2)) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := V d) (b := 1) one_pos
  simp only [neg_one_mul, div_one] at h
  rw [h]; positivity

private lemma scaleConst_pos (d : ℕ) : 0 < scaleConst d :=
  pow_pos (integral_std_pos d) 2

private lemma gaussian_change (B : Mat d) (hB : B.det ≠ 0) :
    (∫ x : V d, gauss (Bᵀ * B) x) =
      |B.det|⁻¹ * ∫ x : V d, Real.exp (-(‖x‖ ^ 2)) := by
  let L : V d →ₗ[ℝ] V d := Matrix.toLpLin 2 2 B
  have hL : LinearMap.det L = B.det := LinearMap.det_toLpLin 2 B
  have hc := L.continuous_of_finiteDimensional
  have hmeas := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (V d)) (f := L) (hL.trans_ne hB)
  have he : Continuous (fun x : V d => Real.exp (-(‖x‖ ^ 2))) := by fun_prop
  simp only [gauss, quad_gram]
  change (∫ x, Real.exp (-(‖L x‖ ^ 2))) = _
  rw [← integral_map hc.measurable.aemeasurable he.aestronglyMeasurable, hmeas, hL,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, abs_inv]

private lemma gaussian_factor {Q : Mat d} (hQ : Q.PosDef) :
    Q.det * (∫ x, gauss Q x) ^ 2 = scaleConst d := by
  obtain ⟨B, rfl, hB⟩ := gram hQ
  rw [gaussian_change B hB, det_mul, det_transpose, mul_pow, inv_pow, sq_abs, scaleConst]
  field_simp

private lemma gauss_integrable {Q : Mat d} (hQ : Q.PosDef) :
    Integrable (gauss Q) := by
  by_contra hi
  have h := gaussian_factor hQ
  rw [integral_undef hi, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at h
  exact (scaleConst_pos d).ne h

/-! ### Arbitrary 2D rotations of the first two columns -/

private def horizontal (d : ℕ) (r : ℝ) (p : V d × V d) := (p.1 + r • p.2, p.2)
private def vertical (d : ℕ) (r : ℝ) (p : V d × V d) := (p.1, p.2 + r • p.1)

private lemma horizontal_mp (d : ℕ) (r : ℝ) : MeasurePreserving (horizontal d r) := by
  have hm : Measurable (horizontal d r) := by unfold horizontal; fun_prop
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.volume_eq_prod, Measure.prod_apply_symm (hm hs),
    Measure.prod_apply_symm hs]
  exact lintegral_congr fun y => measure_preimage_add_right volume (r • y)
    ((fun x => (x, y)) ⁻¹' s)

private lemma vertical_mp (d : ℕ) (r : ℝ) : MeasurePreserving (vertical d r) := by
  have hm : Measurable (vertical d r) := by unfold vertical; fun_prop
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.volume_eq_prod, Measure.prod_apply (hm hs),
    Measure.prod_apply hs]
  exact lintegral_congr fun x => measure_preimage_add_right volume (r • x)
    (Prod.mk x ⁻¹' s)

private def rotate2 (d : ℕ) (c s : ℝ) (p : V d × V d) : V d × V d :=
  (c • p.1 + s • p.2, (-s) • p.1 + c • p.2)

private lemma rotate2_mp (d : ℕ) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    MeasurePreserving (rotate2 d c s) := by
  by_cases hs : s = 0
  · subst hs
    have hc2 : c ^ 2 = 1 := by nlinarith
    rcases sq_eq_one_iff.mp hc2 with rfl | rfl
    · have heq : rotate2 d 1 0 = id := by
        funext ⟨x, y⟩; simp [rotate2]
      rw [heq]; exact MeasurePreserving.id volume
    · have heq : rotate2 d (-1) 0 = Prod.map (fun x : V d => -x) (fun y : V d => -y) := by
        funext ⟨x, y⟩; simp [rotate2]
      rw [heq]
      exact (Measure.measurePreserving_neg (volume : Measure (V d))).prod
        (Measure.measurePreserving_neg (volume : Measure (V d)))
  · let r : ℝ := (1 - c) / s
    have hrs : r * s = 1 - c := div_mul_cancel₀ _ hs
    have hsr : s * r = 1 - c := by rw [mul_comm]; exact hrs
    have hr1c : r * (1 + c) = s := by
      dsimp only [r]; rw [div_mul_eq_mul_div, show (1 - c) * (1 + c) = 1 - c ^ 2 by ring,
        show 1 - c ^ 2 = s ^ 2 by linarith, sq, mul_div_cancel_left₀ _ hs]
    have hrr : r * (-s) * r = -((1 - c) * r) := by
      rw [mul_neg, hrs]; ring
    have e : rotate2 d c s = horizontal d r ∘ vertical d (-s) ∘ horizontal d r := by
      funext ⟨x, y⟩
      simp only [Function.comp_apply, horizontal, vertical, rotate2]
      apply Prod.ext
      · dsimp only
        rw [smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
        match_scalars <;> linarith [hrs, hsr, hr1c, hrr]
      · dsimp only
        rw [smul_add, smul_smul]
        match_scalars <;> linarith [hrs, hsr]
    rw [e]
    exact (horizontal_mp d r).comp ((vertical_mp d (-s)).comp (horizontal_mp d r))

private def rotateCol2 (d : ℕ) (c s : ℝ) : Three d → Three d := Prod.map (rotate2 d c s) id

private lemma rotateCol2_mp (d : ℕ) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    MeasurePreserving (rotateCol2 d c s) :=
  (rotate2_mp d hcs).prod (MeasurePreserving.id volume)

private def threeG (Q : Mat d) (p : Three d) : ℝ :=
  gauss Q p.1.1 * gauss Q p.1.2 * gauss Q p.2

private lemma quad_expand (Q : Mat d) (x y : V d) (a b : ℝ) :
    quad Q (a • x + b • y) =
      a ^ 2 * quad Q x + b ^ 2 * quad Q y +
      (a * b) * ((x.ofLp ⬝ᵥ Q *ᵥ y.ofLp) + (y.ofLp ⬝ᵥ Q *ᵥ x.ofLp)) := by
  change (a • x.ofLp + b • y.ofLp) ⬝ᵥ Q *ᵥ (a • x.ofLp + b • y.ofLp) = _
  simp only [quad, mulVec_add, add_dotProduct, dotProduct_add, smul_dotProduct,
    mulVec_smul, dotProduct_smul, smul_eq_mul]
  ring

private lemma gauss_rotate2 (Q : Mat d) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (p : Three d) :
    threeG Q (rotateCol2 d c s p) = threeG Q p := by
  simp only [threeG, gauss, rotateCol2, Prod.map, rotate2, id_eq, ← Real.exp_add]
  congr 1
  rw [quad_expand, quad_expand, neg_sq s]
  have h1 : (c ^ 2 + s ^ 2) * quad Q p.1.1 = quad Q p.1.1 := by rw [hcs, one_mul]
  have h2 : (c ^ 2 + s ^ 2) * quad Q p.1.2 = quad Q p.1.2 := by rw [hcs, one_mul]
  linarith

private lemma threeG_integrable {Q : Mat d} (hQ : Q.PosDef) : Integrable (threeG Q) := by
  have h := gauss_integrable hQ
  exact (h.mul_prod h).mul_prod h

private lemma threeG_integral (Q : Mat d) (f : V d → ℝ) :
    (∫ p : Three d, threeG Q p * f p.1.1) =
    (∫ x, gauss Q x * f x) * (∫ x, gauss Q x) ^ 2 := by
  have h :
      (fun p : Three d => threeG Q p * f p.1.1) =
      (fun p : Three d => (gauss Q p.1.1 * f p.1.1 * gauss Q p.1.2) * gauss Q p.2) := by
    funext p; unfold threeG; ring
  rw [h, Measure.volume_eq_prod (V d × V d) (V d),
    integral_prod_mul (fun w : V d × V d => gauss Q w.1 * f w.1 * gauss Q w.2) (gauss Q),
    Measure.volume_eq_prod (V d) (V d),
    integral_prod_mul (fun x : V d => gauss Q x * f x) (gauss Q)]
  ring

private def Small (f : V d → ℝ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

private lemma small_mul {f : V d → ℝ} (hf : Small f) {g : V d → ℝ}
    (hg : Integrable g) : Integrable (fun x => g x * f x) := by
  obtain ⟨hm, C, hC⟩ := hf
  exact hg.mul_bdd hm.aestronglyMeasurable (Filter.Eventually.of_forall hC)

private lemma small_col {f : V d → ℝ} (hf : Small f) {G : Three d → ℝ}
    (hG : Integrable G) : Integrable (fun p => G p * f p.1.1) := by
  obtain ⟨hm, C, hC⟩ := hf
  exact hG.mul_bdd (hm.comp (measurable_fst.comp measurable_fst)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => hC p.1.1)

/-- Equality of the first-column marginal and invariance under ALL 2D rotations of the
first two columns. -/
private structure Lift (f : V d → ℝ) (G : Three d → ℝ) : Prop where
  int_s : Integrable f
  int_l : Integrable G
  rot : ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 → ∀ p, G (rotateCol2 d c s p) = G p
  first : ∀ F : V d → ℝ, Small F →
    (∫ p : Three d, G p * F p.1.1) = scaleConst d * ∫ x, f x * F x

private lemma gauss_lift {Q : Mat d} (hQ : Q.PosDef) :
    Lift (gauss Q) (fun p => Q.det * threeG Q p) := by
  refine ⟨gauss_integrable hQ, (threeG_integrable hQ).const_mul _, ?_, ?_⟩
  · intro c s hcs p
    rw [gauss_rotate2 Q hcs p]
  · intro F _
    simp only [mul_assoc Q.det, integral_const_mul, threeG_integral]
    rw [← gaussian_factor hQ]; ring

private lemma Lift.add {f g : V d → ℝ} {G H : Three d → ℝ} (hf : Lift f G) (hg : Lift g H) :
    Lift (fun x => f x + g x) (fun p => G p + H p) := by
  refine ⟨hf.int_s.add hg.int_s, hf.int_l.add hg.int_l, ?_, ?_⟩
  · intro c s hcs p; rw [hf.rot c s hcs p, hg.rot c s hcs p]
  · intro F hF
    simp only [add_mul]
    rw [integral_add (small_col hF hf.int_l) (small_col hF hg.int_l),
      integral_add (small_mul hF hf.int_s) (small_mul hF hg.int_s),
      hf.first F hF, hg.first F hF, mul_add]

private lemma Lift.neg {f : V d → ℝ} {G : Three d → ℝ} (hf : Lift f G) :
    Lift (fun x => -f x) (fun p => -G p) := by
  refine ⟨hf.int_s.neg, hf.int_l.neg, ?_, ?_⟩
  · intro c s hcs p; rw [hf.rot c s hcs p]
  · intro F hF
    simp only [neg_mul, integral_neg, hf.first F hF, mul_neg]

private def GoodFamily {n : ℕ} (w : Fin n → ℝ) (F : Fin n → V d → ℝ) : Prop :=
  ∀ x : Fin n → V d, (∑ i, w i • x i) = 0 → 0 ≤ ∑ i, F i (x i)

private lemma rotateCol2_sum {n : ℕ} {w cx cy : Fin n → ℝ}
    (hx : ∑ i, w i * cx i = 0) (hy : ∑ i, w i * cy i = 0) (p : Three d) :
    ∑ i, w i • (rotateCol2 d (cx i) (cy i) p).1.1 = 0 := by
  simp only [rotateCol2, Prod.map, rotate2, smul_add, smul_smul, Finset.sum_add_distrib,
    ← Finset.sum_smul, hx, hy, zero_smul, add_zero]

private lemma Lift.nonneg_family {f : V d → ℝ} {G : Three d → ℝ} (hl : Lift f G)
    (hp : ∀ p, 0 ≤ G p) {n : ℕ} {w cx cy : Fin n → ℝ}
    (hcs : ∀ i, (cx i) ^ 2 + (cy i) ^ 2 = 1)
    (hsumx : ∑ i, w i * cx i = 0) (hsumy : ∑ i, w i * cy i = 0)
    {F : Fin n → V d → ℝ} (hF : ∀ i, Small (F i)) (hG : GoodFamily w F) :
    0 ≤ ∑ i, ∫ x, f x * F i x := by
  let W (i : Fin n) (p : Three d) := G p * F i p.1.1
  have hi (i : Fin n) : Integrable (W i) := small_col (hF i) hl.int_l
  have hi_rot (i : Fin n) : Integrable (fun p => W i (rotateCol2 d (cx i) (cy i) p)) :=
    (rotateCol2_mp d (hcs i)).integrable_comp_of_integrable (hi i)
  have he (i : Fin n) : (∫ p, W i (rotateCol2 d (cx i) (cy i) p)) = ∫ p, W i p := by
    have hm := rotateCol2_mp d (hcs i)
    have ha : AEStronglyMeasurable (W i) (volume.map (rotateCol2 d (cx i) (cy i))) := by
      rw [hm.map_eq]; exact (hi i).aestronglyMeasurable
    rw [← integral_map hm.measurable.aemeasurable ha, hm.map_eq]
  have hsum : 0 ≤ ∫ p, ∑ i, W i (rotateCol2 d (cx i) (cy i) p) := by
    apply integral_nonneg
    intro p
    change 0 ≤ ∑ i, G (rotateCol2 d (cx i) (cy i) p) * F i (rotateCol2 d (cx i) (cy i) p).1.1
    have hrew : (∑ i, G (rotateCol2 d (cx i) (cy i) p) * F i (rotateCol2 d (cx i) (cy i) p).1.1) =
        G p * ∑ i, F i (rotateCol2 d (cx i) (cy i) p).1.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hl.rot (cx i) (cy i) (hcs i) p]
    rw [hrew]
    exact mul_nonneg (hp p) (hG (fun i => (rotateCol2 d (cx i) (cy i) p).1.1)
      (rotateCol2_sum hsumx hsumy p))
  rw [integral_finsetSum Finset.univ fun i _ => hi_rot i] at hsum
  simp only [he] at hsum
  have hsc : (∑ i, ∫ p, W i p) = scaleConst d * ∑ i, ∫ x, f x * F i x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hl.first (F i) (hF i)
  rw [hsc] at hsum
  exact nonneg_of_mul_nonneg_right hsum (scaleConst_pos d)

/-! ### Exponential cutoffs and rank-one positive lifts -/

private inductive ExpPair : (ℝ → ℝ) → (ℝ → ℝ) → Prop
  | atom (a : ℝ) (ha : 0 ≤ a) : ExpPair (fun t => Real.exp (-(a * t)))
      (fun t => a * Real.exp (-(a * t)))
  | add {f g F G : ℝ → ℝ} : ExpPair f F → ExpPair g G →
      ExpPair (fun t => f t + g t) (fun t => F t + G t)
  | neg {f F : ℝ → ℝ} : ExpPair f F → ExpPair (fun t => -f t) (fun t => -F t)

private lemma ExpPair.shift {f F : ℝ → ℝ} (h : ExpPair f F) (a : ℝ) (ha : 0 ≤ a) :
    ExpPair (fun t => Real.exp (-(a * t)) * f t)
      (fun t => Real.exp (-(a * t)) * (a * f t + F t)) := by
  induction h with
  | atom b hb =>
    convert! ExpPair.atom (a + b) (add_nonneg ha hb) using 1
    · funext t; rw [← Real.exp_add, add_mul, neg_add]
    · funext t; rw [← add_mul, mul_left_comm, ← Real.exp_add, add_mul a b t, neg_add]
  | add _ _ ih jk => convert! ih.add jk using 1 <;> funext t <;> ring
  | neg _ ih => convert! ih.neg using 1 <;> funext t <;> ring

private def cutoff (a : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  1 - (1 - Real.exp (-(a * t))) ^ (n + 1)

private def rate (a : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ((n : ℝ) + 1) * a * Real.exp (-(a * t)) * (1 - Real.exp (-(a * t))) ^ n

private lemma cutoff_pair (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    ExpPair (cutoff a n) (rate a n) := by
  induction n with
  | zero => convert! ExpPair.atom a ha using 1 <;> funext t <;> simp [cutoff, rate]
  | succ n ih =>
    convert! (ih.add (ExpPair.atom a ha)).add (ih.shift a ha).neg using 1
    · funext t; simp only [cutoff, pow_succ]; ring
    · funext t; simp only [cutoff, rate, Nat.cast_succ, pow_succ]; ring

private lemma cutoff_range {a : ℝ} (ha : 0 ≤ a) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 < cutoff a n t ∧ cutoff a n t ≤ 1 ∧ 0 ≤ rate a n t := by
  have he : 0 ≤ 1 - Real.exp (-(a * t)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha ht)))
  have ht1 : 1 - Real.exp (-(a * t)) < 1 := sub_lt_self _ (Real.exp_pos _)
  refine ⟨sub_pos.mpr (pow_lt_one₀ he ht1 (Nat.succ_ne_zero n)),
    sub_le_self _ (pow_nonneg he _), ?_⟩
  unfold rate; positivity

private def dotSq (v : Col d) (x : V d) : ℝ := (coord v x) ^ 2

private def tot (v : Col d) (p : Three d) : ℝ :=
  dotSq v p.1.1 + dotSq v p.1.2 + dotSq v p.2

private lemma tot_nonneg (v : Col d) (p : Three d) : 0 ≤ tot v p :=
  add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

private lemma gauss_update (Q : Mat d) (v : Col d) (a : ℝ) (x : V d) :
    gauss (Q + a • rankOne v) x = gauss Q x * Real.exp (-(a * dotSq v x)) := by
  rw [gauss, quad_update, neg_add, Real.exp_add, gauss, dotSq]

private lemma threeG_update (Q : Mat d) (v : Col d) (a : ℝ) (p : Three d) :
    threeG (Q + a • rankOne v) p = threeG Q p * Real.exp (-(a * tot v p)) := by
  simp only [threeG, gauss, quad_update, ← Real.exp_add, tot, dotSq]
  congr 1; ring

private lemma threeG_nonneg (Q : Mat d) (p : Three d) : 0 ≤ threeG Q p := by
  unfold threeG gauss; positivity

private structure Background (f : V d → ℝ) (W : Three d → ℝ) (D : Three d → Mat d) : Prop where
  pos : ∀ p, 0 ≤ W p
  psd : ∀ p, (D p).PosSemidef
  rep : ∀ Q : Mat d, Q.PosDef → Lift (fun x => gauss Q x * f x)
    (fun p => (Q + D p).det * W p * threeG Q p)

private lemma bg_one (d : ℕ) : Background (d := d) (fun _ => 1) (fun _ => 1) (fun _ => 0) := by
  refine ⟨fun _ => zero_le_one, fun _ => PosSemidef.zero, ?_⟩
  intro Q hQ; simpa using gauss_lift hQ

private lemma Background.extend {f : V d → ℝ} {W : Three d → ℝ} {D : Three d → Mat d}
    (B : Background f W D) {Q : Mat d} (hQ : Q.PosDef) (v : Col d)
    {g j : ℝ → ℝ} (hg : ExpPair g j) :
    Lift (fun x => gauss Q x * f x * g (dotSq v x))
      (fun p => ((Q + D p).det * g (tot v p) +
        ((Q + D p + rankOne v).det - (Q + D p).det) * j (tot v p)) * W p * threeG Q p) := by
  induction hg with
  | atom a ha =>
    convert! B.rep _ (pd_update hQ v ha) using 1
    · funext x; rw [gauss_update]; ring
    · funext p
      rw [threeG_update, add_right_comm Q (a • rankOne v) (D p),
        det_update (hQ.add_posSemidef (B.psd p))]
      ring
  | add _ _ ih jk => convert! ih.add jk using 1 <;> funext x <;> ring
  | neg _ ih => convert! ih.neg using 1 <;> funext x <;> ring

private def Can (f : V d → ℝ) : Prop := ∃ W D, Background f W D

private lemma can_one (d : ℕ) : Can (d := d) (fun _ => 1) := ⟨_, _, bg_one d⟩

private lemma Can.factor {f : V d → ℝ} (hc : Can f) (v : Col d) {g j : ℝ → ℝ}
    (hg : ExpPair g j) (hp : ∀ t : ℝ, 0 ≤ t → 0 < g t ∧ 0 ≤ j t) :
    Can (fun x => f x * g (dotSq v x)) := by
  obtain ⟨W, D, B⟩ := hc
  let r (p : Three d) := j (tot v p) / g (tot v p)
  have hr (p : Three d) : 0 ≤ r p := by
    obtain ⟨h1, h2⟩ := hp _ (tot_nonneg v p)
    exact div_nonneg h2 h1.le
  refine ⟨fun p => W p * g (tot v p), fun p => D p + r p • rankOne v, ?_, ?_, ?_⟩
  · intro p; exact mul_nonneg (B.pos p) (hp _ (tot_nonneg v p)).1.le
  · intro p; exact (B.psd p).add ((rank_psd v).smul (hr p))
  · intro Q hQ
    convert! B.extend hQ v hg using 1
    · funext x; exact (mul_assoc _ _ _).symm
    · funext p
      have h0 := (hp _ (tot_nonneg v p)).1
      rw [← add_assoc, det_update (hQ.add_posSemidef (B.psd p))]
      unfold r; field_simp

private lemma Can.cut {f : V d → ℝ} (hc : Can f) (v : Col d) {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    Can (fun x => f x * cutoff a n (dotSq v x)) :=
  hc.factor v (cutoff_pair a ha n) (fun _ ht =>
    ⟨(cutoff_range ha n ht).1, (cutoff_range ha n ht).2.2⟩)

private lemma Can.integrable {f : V d → ℝ} (hc : Can f) {Q : Mat d} (hQ : Q.PosDef) :
    Integrable (fun x => gauss Q x * f x) := by
  obtain ⟨W, D, B⟩ := hc; exact (B.rep Q hQ).int_s

private lemma Can.nonneg_family {f : V d → ℝ} (hc : Can f) {Q : Mat d} (hQ : Q.PosDef)
    {n : ℕ} {w cx cy : Fin n → ℝ}
    (hcs : ∀ i, (cx i) ^ 2 + (cy i) ^ 2 = 1)
    (hsumx : ∑ i, w i * cx i = 0) (hsumy : ∑ i, w i * cy i = 0)
    {F : Fin n → V d → ℝ} (hF : ∀ i, Small (F i)) (hg : GoodFamily w F) :
    0 ≤ ∑ i, ∫ x, gauss Q x * f x * F i x := by
  obtain ⟨W, D, B⟩ := hc
  refine (B.rep Q hQ).nonneg_family ?_ hcs hsumx hsumy hF hg
  intro p
  exact mul_nonneg (mul_nonneg (hQ.add_posSemidef (B.psd p)).det_pos.le (B.pos p))
    (threeG_nonneg Q p)

private def count (n : ℕ) : ℕ := ⌈Real.exp ((n : ℝ) ^ 2 + n)⌉₊
private def damp (n : ℕ) (t : ℝ) : ℝ := cutoff ((n : ℝ) ^ 2) (count n) t

private lemma damp_range (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ damp n t ∧ damp n t ≤ 1 := by
  have h := cutoff_range (sq_nonneg (n : ℝ)) (count n) ht
  exact ⟨h.1.le, h.2.1⟩

private lemma damp_lower (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 1) :
    1 - Real.exp (-(n : ℝ)) ≤ damp n t := by
  let a := Real.exp (-((n : ℝ) ^ 2 * t))
  have ha : 0 ≤ 1 - a :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) ht)))
  have hn : (n : ℝ) ≤ (↑(count n + 1) : ℝ) * a := by
    calc (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
      _ ≤ Real.exp ((n : ℝ) ^ 2 + n) * a := by
        unfold a; rw [← Real.exp_add, Real.exp_le_exp]
        nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (n : ℝ))]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        rw [Nat.cast_succ]
        exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  unfold damp cutoff
  apply sub_le_sub_left
  calc (1 - a) ^ (count n + 1) ≤ Real.exp (-a) ^ (count n + 1) :=
        pow_le_pow_left₀ ha (Real.one_sub_le_exp_neg a) _
    _ ≤ _ := by rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_neg]; exact neg_le_neg hn

private lemma damp_upper {t : ℝ} (ht : 1 < t) :
    ∀ᶠ n : ℕ in atTop, damp n t ≤ 3 * Real.exp (-(n : ℝ)) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (2 / (t - 1))] with n hn
  have hn' := (div_le_iff₀ (sub_pos.mpr ht)).mp hn
  have h0 : 0 ≤ (n : ℝ) := by positivity
  let a := Real.exp (-((n : ℝ) ^ 2 * t))
  have ha : a ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (zero_le_one.trans ht.le)))
  have hcount : (↑(count n + 1) : ℝ) ≤ 3 * Real.exp ((n : ℝ) ^ 2 + n) := by
    rw [Nat.cast_succ]; unfold count
    have he : 1 ≤ Real.exp ((n : ℝ) ^ 2 + n) := Real.one_le_exp_iff.mpr (by positivity)
    linarith [Nat.ceil_lt_add_one (Real.exp_pos ((n : ℝ) ^ 2 + n)).le]
  calc damp n t ≤ (↑(count n + 1) : ℝ) * a := by
        have hs := one_add_mul_le_pow (show -2 ≤ -a by linarith) (count n + 1)
        change 1 - (1 - a) ^ (count n + 1) ≤ _
        rw [sub_eq_add_neg 1 a]; linarith
    _ ≤ 3 * Real.exp ((n : ℝ) ^ 2 + n) * a :=
        mul_le_mul_of_nonneg_right hcount (Real.exp_pos _).le
    _ ≤ _ := by
        unfold a; rw [mul_assoc, ← Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [Real.exp_le_exp]
        nlinarith [mul_le_mul_of_nonneg_left hn' h0]

private lemma damp_tendsto {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => damp n t) atTop (𝓝 (if t ≤ 1 then 1 else 0)) := by
  have h0 : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  split_ifs with h
  · have h1 : Tendsto (fun n : ℕ => 1 - Real.exp (-(n : ℝ))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
      (fun n => damp_lower n ht h) (fun n => (damp_range n ht).2)
  · refine squeeze_zero' (Eventually.of_forall fun n => (damp_range n ht).1)
      (damp_upper (lt_of_not_ge h)) ?_
    simpa using h0.const_mul 3

private inductive Weight : (V d → ℝ) → Prop
  | base {f : V d → ℝ} : Can f → (∀ x, ‖f x‖ ≤ 1) → Weight f
  | lim {f : ℕ → V d → ℝ} {g : V d → ℝ} : (∀ n, Weight (f n)) →
      (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) → Weight g

private lemma Weight.bound {f : V d → ℝ} (hf : Weight f) (x : V d) : ‖f x‖ ≤ 1 := by
  induction hf with
  | base _ hb => exact hb x
  | lim _ h ih => exact le_of_tendsto' (h x).norm ih

private lemma Weight.damped {f : V d → ℝ} (hf : Weight f) (v : Col d) (n : ℕ) :
    Weight (fun x => f x * damp n (dotSq v x)) := by
  induction hf with
  | base hc hb =>
    refine .base (hc.cut v (sq_nonneg (n : ℝ)) (count n)) ?_
    intro x
    obtain ⟨h0, h1⟩ := damp_range n (show 0 ≤ dotSq v x from sq_nonneg _)
    rw [norm_mul, Real.norm_of_nonneg h0]
    exact mul_le_one₀ (hb x) h0 h1
  | lim _ h ih => exact .lim ih (fun x => (h x).mul_const _)

private def strip (v : Col d) : Set (V d) := {x | dotSq v x ≤ 1}
private def Admits (S : Set (V d)) : Prop := Weight (S.indicator (fun _ => (1 : ℝ)))

private lemma admits_univ (d : ℕ) : Admits (univ : Set (V d)) := by
  unfold Admits; rw [Set.indicator_univ]; exact .base (can_one d) (by simp)

private lemma Admits.inter {S : Set (V d)} (hS : Admits S) (v : Col d) : Admits (S ∩ strip v) := by
  unfold Admits at *
  refine .lim (fun n => hS.damped v n) ?_
  intro x
  have h := damp_tendsto (show 0 ≤ dotSq v x from sq_nonneg _)
  convert! h.const_mul (S.indicator (fun _ => (1 : ℝ)) x) using 2
  by_cases hx : x ∈ S <;> by_cases hv : dotSq v x ≤ 1 <;>
    simp [Set.indicator, strip, hx, hv]

private lemma Weight.test_family {f : V d → ℝ} (hf : Weight f) {Q : Mat d} (hQ : Q.PosDef)
    {n : ℕ} {w cx cy : Fin n → ℝ}
    (hcs : ∀ i, (cx i) ^ 2 + (cy i) ^ 2 = 1)
    (hsumx : ∑ i, w i * cx i = 0) (hsumy : ∑ i, w i * cy i = 0)
    {F : Fin n → V d → ℝ} (hF : ∀ i, Small (F i)) (hg : GoodFamily w F) :
    (∀ i, AEStronglyMeasurable (fun x => gauss Q x * f x * F i x) volume) ∧
    0 ≤ ∑ i, ∫ x, gauss Q x * f x * F i x := by
  induction hf with
  | base hc _ =>
    exact ⟨fun i => (small_mul (hF i) (hc.integrable hQ)).aestronglyMeasurable,
      hc.nonneg_family hQ hcs hsumx hsumy hF hg⟩
  | @lim f g hw h ih =>
    let U (i : Fin n) (k : ℕ) (x : V d) := gauss Q x * f k x * F i x
    let W (i : Fin n) (x : V d) := gauss Q x * g x * F i x
    have hm (i : Fin n) (k : ℕ) : AEStronglyMeasurable (U i k) volume := (ih k).1 i
    have ht (i : Fin n) : ∀ᵐ x ∂volume, Tendsto (fun k => U i k x) atTop (𝓝 (W i x)) :=
      Eventually.of_forall fun x => ((h x).const_mul _).mul_const _
    refine ⟨fun i => aestronglyMeasurable_of_tendsto_ae atTop (hm i) (ht i), ?_⟩
    have hlim (i : Fin n) : Tendsto (fun k => ∫ x, U i k x) atTop (𝓝 (∫ x, W i x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖gauss Q x * F i x‖)
        (hm i) (small_mul (hF i) (gauss_integrable hQ)).norm (fun k => Eventually.of_forall fun x => ?_) (ht i)
      unfold U; rw [mul_right_comm, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) ((hw k).bound x)
    exact ge_of_tendsto' (tendsto_finsetSum Finset.univ fun i _ => hlim i) fun k => (ih k).2

private lemma admits_iInter (v : ℕ → Col d) : Admits (⋂ i, strip (v i)) := by
  let S (n : ℕ) : Set (V d) := {x | ∀ i < n, x ∈ strip (v i)}
  have hS (n : ℕ) : Admits (S n) := by
    induction n with
    | zero => simpa [S] using admits_univ d
    | succ n ih =>
      have he : S (n + 1) = S n ∩ strip (v n) := by
        ext x; simp only [S, mem_ofPred_eq, mem_inter_iff, Nat.forall_lt_succ_right]
      rw [he]; exact ih.inter _
  unfold Admits at *
  refine .lim hS ?_
  intro x
  apply tendsto_const_nhds.congr'
  by_cases hx : x ∈ ⋂ i, strip (v i)
  · exact Eventually.of_forall fun n => by
      have hn : x ∈ S n := fun i _ => mem_iInter.mp hx i
      simp only [indicator_of_mem hx, indicator_of_mem hn]
  · obtain ⟨i, hi⟩ := not_forall.mp (mt mem_iInter.mpr hx)
    filter_upwards [eventually_gt_atTop i] with n hn
    have hn' : x ∉ S n := fun h => hi (h i hn)
    rw [indicator_of_notMem hx, indicator_of_notMem hn']

private lemma Admits.gauss_test_family {S : Set (V d)} (hS : Admits S) (hm : MeasurableSet S)
    {Q : Mat d} (hQ : Q.PosDef) {n : ℕ} {w cx cy : Fin n → ℝ}
    (hcs : ∀ i, (cx i) ^ 2 + (cy i) ^ 2 = 1)
    (hsumx : ∑ i, w i * cx i = 0) (hsumy : ∑ i, w i * cy i = 0)
    {F : Fin n → V d → ℝ} (hF : ∀ i, Small (F i)) (hg : GoodFamily w F) :
    0 ≤ ∑ i, ∫ x in S, gauss Q x * F i x := by
  have he (i : Fin n) : S.indicator (fun x => gauss Q x * F i x) =
      fun x => gauss Q x * S.indicator (fun _ => (1 : ℝ)) x * F i x := by
    funext x; by_cases hx : x ∈ S <;> simp [hx]
  simp_rw [← integral_indicator hm, he]
  exact (Weight.test_family hS hQ hcs hsumx hsumy hF hg).2

private lemma coord_inner (v : Col d) (x : V d) :
    coord v x = inner ℝ (WithLp.toLp 2 v : V d) x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, coord, dotProduct_comm]; simp

private lemma strip_closed (v : Col d) : IsClosed (strip v) := by
  have h : Continuous (coord v) := by
    simp_rw [show coord v = fun x => inner ℝ (WithLp.toLp 2 v : V d) x from funext (coord_inner v)]
    fun_prop
  exact isClosed_le (h.pow 2) continuous_const

private lemma strip_sep {K : Set (V d)} (hc : IsClosed K) (hv : Convex ℝ K) (hn : K.Nonempty)
    (hs : ∀ y, y ∈ K ↔ -y ∈ K) {x : V d} (hx : x ∉ K) :
    ∃ v : Col d, K ⊆ strip v ∧ x ∉ strip v := by
  obtain ⟨L, a, hL, hax⟩ := geometric_hahn_banach_closed_point hv hc hx
  obtain ⟨y, hy⟩ := hn
  have hzero : (0 : V d) ∈ K := by simpa using hv.midpoint_mem hy ((hs y).mp hy)
  have ha : 0 < a := by simpa using hL 0 hzero
  let w := (InnerProductSpace.toDual ℝ (V d)).symm L
  let v : Col d := a⁻¹ • w.ofLp
  have he (z : V d) : coord v z = L z / a := by
    rw [coord, show v = a⁻¹ • w.ofLp from rfl, smul_dotProduct, smul_eq_mul]
    have h : w.ofLp ⬝ᵥ z.ofLp = L z := by
      change coord w.ofLp z = _; rw [coord_inner]; exact InnerProductSpace.toDual_symm_apply
    rw [h, div_eq_inv_mul]
  refine ⟨v, ?_, ?_⟩
  · intro z hz
    change (coord v z) ^ 2 ≤ 1
    rw [sq_le_one_iff_abs_le_one, he, abs_div, abs_of_pos ha, div_le_iff₀ ha, one_mul, abs_le]
    have hneg := hL (-z) ((hs z).mp hz)
    rw [map_neg] at hneg
    exact ⟨by linarith, (hL z hz).le⟩
  · change ¬ (coord v x) ^ 2 ≤ 1
    rw [sq_le_one_iff_abs_le_one, he]
    exact not_le_of_gt (lt_of_lt_of_le ((one_lt_div ha).mpr hax) (le_abs_self _))

private lemma admits_convex {K : Set (V d)} (hc : IsClosed K) (hv : Convex ℝ K) (hn : K.Nonempty)
    (hs : ∀ y, y ∈ K ↔ -y ∈ K) : Admits K := by
  let I := {v : Col d // K ⊆ strip v}
  let U (v : I) := (strip v.val)ᶜ
  obtain ⟨T, hT, he⟩ := TopologicalSpace.isOpen_iUnion_countable U
    (fun v => (strip_closed v.val).isOpen_compl)
  have hzero : K ⊆ strip (0 : Col d) := by
    intro x _; change (coord 0 x) ^ 2 ≤ 1; simp [coord]
  let w : I := ⟨0, hzero⟩
  obtain ⟨f, hf⟩ := (hT.insert w).exists_eq_range (insert_nonempty _ _)
  have heq : K = ⋂ i, strip (f i).val := by
    ext x; constructor
    · exact fun hx => mem_iInter.mpr fun i => (f i).property hx
    · intro hx; by_contra h
      obtain ⟨v, hK, hnot⟩ := strip_sep hc hv hn hs h
      have hu : x ∈ ⋃ v, U v := mem_iUnion.mpr ⟨⟨v, hK⟩, hnot⟩
      rw [← he] at hu
      obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.mp hu
      have hj' : j ∈ range f := hf ▸ (show j ∈ insert w T from mem_insert_of_mem w hj)
      obtain ⟨i, rfl⟩ := hj'
      exact hjx (mem_iInter.mp hx i)
  rw [heq]; exact admits_iInter _

private lemma Admits.test_family {S : Set (V d)} (hS : Admits S) (hm : MeasurableSet S)
    (hvol : volume S ≠ ∞) {n : ℕ} {w cx cy : Fin n → ℝ}
    (hcs : ∀ i, (cx i) ^ 2 + (cy i) ^ 2 = 1)
    (hsumx : ∑ i, w i * cx i = 0) (hsumy : ∑ i, w i * cy i = 0)
    {F : Fin n → V d → ℝ} (hF : ∀ i, Small (F i)) (hg : GoodFamily w F) :
    0 ≤ ∑ i, ∫ x in S, F i x := by
  let a (k : ℕ) := 1 / ((k : ℝ) + 1)
  let Q (k : ℕ) := a k • (1 : Mat d)
  have ha (k : ℕ) : 0 < a k := by unfold a; positivity
  have hp (k : ℕ) : (Q k).PosDef := PosDef.one.smul (ha k)
  have ht : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim (i : Fin n) :
      Tendsto (fun k => ∫ x in S, gauss (Q k) x * F i x) atTop (𝓝 (∫ x in S, F i x)) := by
    obtain ⟨C, hC⟩ := (hF i).2
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun k => (small_mul (hF i) (gauss_integrable (hp k))).restrict.aestronglyMeasurable)
      (integrableOn_const hvol) (fun k => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · have hle : gauss (Q k) x ≤ 1 := by
        unfold Q; rw [gauss, Real.exp_le_one_iff, neg_nonpos, quad_smul, quad_eye]
        exact mul_nonneg (ha k).le (sq_nonneg _)
      rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ gauss (Q k) x from (Real.exp_pos _).le)]
      exact (mul_le_of_le_one_left (norm_nonneg _) hle).trans (hC x)
    · have h1 : Tendsto (fun k => gauss (Q k) x) atTop (𝓝 1) := by
        simp only [gauss, Q, quad_smul, quad_eye]
        simpa using (ht.mul_const (‖x‖ ^ 2)).neg.rexp
      simpa using h1.mul_const (F i x)
  exact ge_of_tendsto' (tendsto_finsetSum Finset.univ fun i _ => hlim i)
    fun k => hS.gauss_test_family hm (hp k) hcs hsumx hsumy hF hg

private lemma extend_family {K : Set (V d)} (hK : IsCompact K) {n : ℕ} {w : Fin n → ℝ}
    (f : Fin n → BoundedContinuousFunction (V d) ℝ)
    (hf : ∀ x : Fin n → V d, (∀ i, x i ∈ K) → (∑ i, w i • x i) = 0 → 0 ≤ ∑ i, f i (x i)) :
    ∃ F : Fin n → V d → ℝ, (∀ i, Small (F i)) ∧ GoodFamily w F ∧
      ∀ i, ∀ x ∈ K, F i x = f i x := by
  classical
  let C : ℝ := ∑ i : Fin n, ‖f i‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hle_C (i : Fin n) (x : V d) : ‖f i x‖ ≤ C :=
    (f i).norm_coe_le_norm x |>.trans
      (Finset.single_le_sum (fun j _ => norm_nonneg (f j)) (Finset.mem_univ i))
  let M : ℝ := (n : ℝ) * C
  have hM : 0 ≤ M := mul_nonneg (Nat.cast_nonneg n) hC
  let F (i : Fin n) : V d → ℝ := K.piecewise (fun x => f i x) (fun _ => M)
  have hin (i : Fin n) (x : V d) (hx : x ∈ K) : F i x = f i x := by simp [F, hx]
  have hout (i : Fin n) (x : V d) (hx : x ∉ K) : F i x = M := by simp [F, hx]
  have hlow (i : Fin n) (x : V d) : -C ≤ F i x := by
    by_cases hx : x ∈ K
    · rw [hin i x hx]
      exact (abs_le.mp (by simpa [Real.norm_eq_abs] using hle_C i x)).1
    · rw [hout i x hx]; linarith
  refine ⟨F, fun i => ⟨?_, M + C, ?_⟩, ?_, hin⟩
  · exact (f i).continuous.measurable.piecewise hK.isClosed.measurableSet measurable_const
  · intro x
    by_cases hx : x ∈ K
    · rw [hin i x hx]; linarith [hle_C i x]
    · rw [hout i x hx, Real.norm_of_nonneg hM]; linarith
  · intro x hwx
    by_cases hall : ∀ i, x i ∈ K
    · have heq : (∑ i, F i (x i)) = ∑ i, f i (x i) :=
        Finset.sum_congr rfl fun i _ => hin i (x i) (hall i)
      rw [heq]; exact hf x hall hwx
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hout j (x j) hj]
      have herase : ∑ i ∈ Finset.univ.erase j, (-C) ≤ ∑ i ∈ Finset.univ.erase j, F i (x i) :=
        Finset.sum_le_sum fun i _ => hlow i (x i)
      have hcard : ((Finset.univ.erase j : Finset (Fin n)).card : ℝ) ≤ (n : ℝ) := by
        have h1 : (Finset.univ.erase j : Finset (Fin n)).card ≤ n := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
          omega
        exact_mod_cast h1
      rw [Finset.sum_const, nsmul_eq_mul] at herase
      nlinarith

end GaussianLift

/-! ## Section 3: Grand Unification Theorems for Centrally Symmetric Bodies & Asymmetric Fibers -/

section Unification

variable {d : ℕ}

/-- **Master Theorem 1 (`symmetric_weighted_two`)**:
Every origin-symmetric compact convex body `K = -K ⊂ V d` (`d ≥ 1`) satisfies
`Weighted (uniform volume K) 2 0` — i.e., for EVERY `n`, EVERY `T > 0`, and EVERY
weight vector `w : Fin n → [0, T]` with `∑ w i = 2 T`, there exists a joint probability
law of `n` copies of `uniform volume K` satisfying `∑ w i • X i = 0` almost surely! -/
theorem symmetric_weighted_two {K : Set (V d)} (hK : IsConvexBody K)
    (hs : ∀ x, x ∈ K ↔ -x ∈ K) :
    Weighted (uniform volume K) 2 (0 : V d) := by
  have hbody : Body K := hK
  have hprob : IsProbabilityMeasure (uniform volume K) := hbody.prob volume
  have h0K : (0 : V d) ∈ K := by
    obtain ⟨y, hy⟩ := hK.2.2.mono interior_subset
    simpa using hK.2.1.midpoint_mem hy ((hs y).mp hy)
  have hvol_pos : 0 < volume.real K :=
    ENNReal.toReal_pos
      ((isOpen_interior.measure_pos volume hK.2.2).trans_le (measure_mono interior_subset)).ne'
      hK.1.measure_lt_top.ne
  intro n w T hT hw hsum
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn : n = 0 := by omega
    subst hn; simp at hsum; linarith
  have hS_comp : IsCompact {x : Fin n → V d | (∀ i, x i ∈ K) ∧ ∑ i, w i • x i = 0} :=
    (isCompact_pi_infinite fun _ : Fin n => hK.1).inter_right
      (isClosed_eq (by fun_prop : Continuous fun x : Fin n → V d => ∑ i, w i • x i)
        continuous_const)
  have hS_ne : ({x : Fin n → V d | (∀ i, x i ∈ K) ∧ ∑ i, w i • x i = 0}).Nonempty :=
    ⟨fun _ => 0, fun _ => h0K, by simp⟩
  have hjoint : Joint {x : Fin n → V d | (∀ i, x i ∈ K) ∧ ∑ i, w i • x i = 0}
      (fun _ => uniform volume K) := by
    apply JointMoment.joint hS_comp
    intro f
    by_contra hno
    push Not at hno
    have hcont : Continuous (fun x : Fin n → V d => ∑ i, f i (x i)) :=
      continuous_finsetSum _ fun i _ => (f i).continuous.comp (continuous_apply i)
    obtain ⟨x₀, hx₀S, hmin⟩ := hS_comp.exists_isMinOn hS_ne hcont.continuousOn
    let M : ℝ := ∑ i, f i (x₀ i)
    have hlt : ∑ i, ∫ y, f i y ∂uniform volume K < M := hno x₀ hx₀S
    let g (i : Fin n) : BoundedContinuousFunction (V d) ℝ :=
      f i - BoundedContinuousFunction.const (V d) (M / (n : ℝ))
    have hg_nn : ∀ x : Fin n → V d, (∀ i, x i ∈ K) → (∑ i, w i • x i) = 0 →
        0 ≤ ∑ i, g i (x i) := by
      intro x hxK hwx
      have hge : M ≤ ∑ i, f i (x i) := hmin ⟨hxK, hwx⟩
      have hsum_g : (∑ i, g i (x i)) = (∑ i, f i (x i)) - M := by
        simp only [g, BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.const_apply,
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
      linarith
    obtain ⟨cx, cy, hcs, hsumx, hsumy⟩ := exists_unit_circle_balance w hT hw (by simpa using hsum)
    obtain ⟨F, hF, hGood, hFeq⟩ := extend_family hK.1 g hg_nn
    have hadm : Admits K := admits_convex hK.1.isClosed hK.2.1 (hK.2.2.mono interior_subset) hs
    have htest := hadm.test_family hK.1.measurableSet hK.1.measure_ne_top hcs hsumx hsumy hF hGood
    have hint_eq (i : Fin n) : (∫ x in K, F i x) = volume.real K * ∫ y, g i y ∂uniform volume K := by
      have h1 : (∫ x in K, F i x) = ∫ x in K, g i x :=
        integral_congr_ae ((ae_restrict_mem hK.1.measurableSet).mono fun x hx => hFeq i x hx)
      rw [h1, uniform, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul,
        mul_inv_cancel_left₀ hvol_pos.ne']
    simp_rw [hint_eq, ← Finset.mul_sum] at htest
    have hsum_int_nn : 0 ≤ ∑ i, ∫ y, g i y ∂uniform volume K :=
      nonneg_of_mul_nonneg_right htest hvol_pos
    have hsum_int_eq : (∑ i, ∫ y, g i y ∂uniform volume K) =
        (∑ i, ∫ y, f i y ∂uniform volume K) - M := by
      have hi (i : Fin n) : (∫ y, g i y ∂uniform volume K) =
          (∫ y, f i y ∂uniform volume K) - M / (n : ℝ) := by
        change (∫ y, f i y - M / (n : ℝ) ∂uniform volume K) = _
        rw [integral_sub ((f i).integrable _) (integrable_const _), integral_const,
          probReal_univ, one_smul]
      simp_rw [hi, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
    linarith
  obtain ⟨π, hπ, hsupp, hmarg⟩ := hjoint
  refine ⟨π, hπ, hsupp.mono fun x hx => ?_, hmarg⟩
  change ∑ i, w i • x i = (∑ i, w i) • (0 : V d)
  rw [smul_zero]
  exact hx.2

/-- **Master Theorem 2 (`symmetric_mix`)**:
Every centrally symmetric compact convex body `K ⊂ V d` (`d ≥ 1`, about ANY center `c`)
is a full **`MixBody volume K`**! -/
theorem symmetric_mix {K : Set (V d)} (hd : 1 ≤ d) (hK : IsConvexBody K)
    {c : V d} (hs : ∀ x, x ∈ K ↔ c + c - x ∈ K) :
    MixBody volume K := by
  let K₀ : Set (V d) := (fun x => (-c) + x) '' K
  have hK₀_body : IsConvexBody K₀ := by
    refine ⟨hK.1.image (continuous_const.add continuous_id), hK.2.1.translate (-c), ?_⟩
    change (interior ((Homeomorph.addLeft (-c)) '' K)).Nonempty
    rw [← Homeomorph.image_interior]
    exact hK.2.2.image _
  have hK₀_sym : ∀ y, y ∈ K₀ ↔ -y ∈ K₀ := by
    intro y; constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨c + c - x, (hs x).mp hx, ?_⟩
      change (-c) + (c + c - x) = -((-c) + x)
      abel
    · rintro ⟨x, hx, hneg⟩
      have hneg' : (-c) + x = -y := hneg
      have hx' : y = (-c) + (c + c - x) := by
        calc y = -(-y) := (neg_neg y).symm
          _ = -((-c) + x) := by rw [← hneg']
          _ = (-c) + (c + c - x) := by abel
      exact ⟨c + c - x, (hs x).mp hx, hx'.symm⟩
  have hW2 : Weighted (uniform volume K₀) 2 (0 : V d) := symmetric_weighted_two hK₀_body hK₀_sym
  have hmix₀ : MixBody volume K₀ := by
    refine ⟨hK₀_body, 0, ?_⟩
    rw [finrank_euclideanSpace_fin]
    exact Weighted.weaken hW2 (by decide) (by omega)
  have heq : (fun y => c + y) '' K₀ = K := by
    ext x; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa [add_neg_cancel_left] using hz
    · intro hx; exact ⟨(-c) + x, ⟨x, hx, rfl⟩, by change c + ((-c) + x) = x; abel⟩
  rw [← heq]
  exact MixBody.translate hmix₀ c

/-- Every centrally symmetric convex body in `V d` (`d ≥ 1`) is `n`-completely mixable
for EVERY `n ≥ 2` (in particular for all `n ≥ d + 1`)! -/
theorem symmetric_exact_all {K : Set (V d)} (hK : IsConvexBody K)
    {c : V d} (hs : ∀ x, x ∈ K ↔ c + c - x ∈ K) (n : ℕ) (hn : 2 ≤ n) :
    CompletelyMixable n (uniformOn K) := by
  let K₀ : Set (V d) := (fun x => (-c) + x) '' K
  have hK₀_body : IsConvexBody K₀ := by
    refine ⟨hK.1.image (continuous_const.add continuous_id), hK.2.1.translate (-c), ?_⟩
    change (interior ((Homeomorph.addLeft (-c)) '' K)).Nonempty
    rw [← Homeomorph.image_interior]
    exact hK.2.2.image _
  have hK₀_sym : ∀ y, y ∈ K₀ ↔ -y ∈ K₀ := by
    intro y; constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨c + c - x, (hs x).mp hx, ?_⟩
      change (-c) + (c + c - x) = -((-c) + x); abel
    · rintro ⟨x, hx, hneg⟩
      have hneg' : (-c) + x = -y := hneg
      refine ⟨c + c - x, (hs x).mp hx, ?_⟩
      change (-c) + (c + c - x) = y
      calc (-c) + (c + c - x) = -((-c) + x) := by abel
        _ = -(-y) := by rw [hneg']
        _ = y := neg_neg y
  have hW : Weighted (uniform volume K₀) n (0 : V d) :=
    Weighted.weaken (symmetric_weighted_two hK₀_body hK₀_sym) (by decide) hn
  have hK_eq : (fun y => c + y) '' K₀ = K := by
    ext x; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa [add_neg_cancel_left] using hz
    · intro hx; exact ⟨(-c) + x, ⟨x, hx, rfl⟩, by change c + ((-c) + x) = x; abel⟩
  have hWt : Weighted (uniform volume K) n c := by
    have hmap : (uniform volume K₀).map (fun y => c + y) = uniform volume K := by
      have hmp : MeasurePreserving (fun y : V d => c + y) volume volume :=
        measurePreserving_add_left volume c
      have hvol : volume K = volume K₀ := by
        rw [← hK_eq, ← hmp.measure_preimage (hK_eq.symm ▸ hK.1.measurableSet).nullMeasurableSet,
          preimage_image_eq K₀ (add_right_injective c)]
      have hr := Measure.restrict_map (μ := volume) hmp.measurable hK.1.measurableSet
      have hpre : (fun y : V d => c + y) ⁻¹' K = K₀ := by
        rw [← hK_eq, preimage_image_eq K₀ (add_right_injective c)]
      rw [hpre, hmp.map_eq] at hr
      rw [uniform, uniform, Measure.map_smul, hvol, hr]
    rw [← hmap]
    intro k w T hT hw hsum'
    have hJ := hW w T hT hw hsum'
    have hJ' := hJ.push (fun _ y => c + y) (fun _ => by fun_prop) (level_closed _ _).measurableSet
      (fun x hx => by
        change (∑ i, w i • (c + x i)) = (∑ i, w i) • c
        simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
        have hx' : ∑ i, w i • x i = 0 := by
          change ∑ i, w i • x i = (∑ i, w i) • (0 : V d) at hx
          simpa using hx
        rw [hx', add_zero])
    exact hJ'
  have hJ := hWt (fun _ : Fin n => (1 : ℝ)) 1 one_pos (fun _ => ⟨zero_le_one, le_rfl⟩)
    (by simp)
  obtain ⟨π, hπ, hsupp, hmarg⟩ := hJ
  refine ⟨π, hπ, hmarg, n • c, hsupp.mono fun x hx => ?_⟩
  change ∑ i : Fin n, (1 : ℝ) • x i = (∑ _ : Fin n, (1 : ℝ)) • c at hx
  simpa [Nat.cast_smul_eq_nsmul] using hx

/-- **Master Theorem 3 (`symmetric_cone_mix`)**:
Every pyramid / cone over ANY centrally symmetric convex body `B ⊂ V d` (`d ≥ 1`)
is a full `MixBody`, strictly asymmetric, not `2`-mixable, and `Exact n` for all `n ≥ d + 2`! -/
theorem symmetric_cone_mix {B : Set (V d)} (hd : 1 ≤ d) (hB : IsConvexBody B)
    {c : V d} (hs : ∀ x, x ∈ B ↔ c + c - x ∈ B)
    (e : (ℝ × V d) ≃L[ℝ] V (d + 1)) (z : V (d + 1)) :
    let K := (fun x => z + e x) '' pyramid B
    MixBody volume K ∧ IsConvexBody K ∧ Asymmetric K ∧
      ¬ CompletelyMixable 2 (uniformOn K) ∧ ∀ n : ℕ, d + 2 ≤ n → Exact n K := by
  have hm := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (V d))
  have hmix : MixBody volume ((fun x => z + e x) '' pyramid B) :=
    ((symmetric_mix hd hB hs).pyramid).affine volume e z
  have hB_nontriv : B.Nontrivial := by
    obtain ⟨x₀, hx₀⟩ := hB.2.2
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
    let j0 : Fin d := ⟨0, by omega⟩
    let v : V d := (r / 2) • PiLp.single 2 j0 (1 : ℝ)
    have hv_norm : ‖v‖ = r / 2 := by
      dsimp only [v]
      rw [norm_smul, Real.norm_of_nonneg (by positivity),
        PiLp.norm_single (2 : ℝ≥0∞) (fun _ : Fin d => ℝ) j0 (1 : ℝ), norm_one, mul_one]
    have hv_ne : v ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hv_norm; linarith
    refine ⟨x₀, interior_subset hx₀, x₀ + v, hball ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hv_norm]; linarith
    · intro h; exact hv_ne (by simpa using congrArg (· - x₀) h.symm)
  have hasym_pyr : Asymmetric (pyramid B) := pyramid_asymmetric hB_nontriv
  have hasym : Asymmetric ((fun x => z + e x) '' pyramid B) := by
    intro q hq
    apply hasym_pyr (e.symm (q - z))
    intro x hx
    obtain ⟨y, hy, he⟩ := hq (z + e x) (mem_image_of_mem _ hx)
    suffices e.symm (q - z) + e.symm (q - z) - x = y by rwa [this]
    apply e.injective
    have h1 : z + e y = q + q - (z + e x) := he
    rw [map_sub, map_add, e.apply_symm_apply]
    exact eq_of_sub_eq_zero (by
      rw [show (q - z) + (q - z) - e x - e y = (q + q - (z + e x)) - (z + e y) by abel, h1, sub_self])
  exact ⟨hmix, hmix.1, hasym, not_two hmix.1 hasym, fun n hn => hmix.exact n hn⟩

/-- **Master Theorem 4 (`symmetric_frustum_mix`)**:
Every frustum `frustum a B` (`a ∈ [0, 1]`) over ANY centrally symmetric convex body
`B ⊂ V d` (`d ≥ 1`) is a full `MixBody`! -/
theorem symmetric_frustum_mix {B : Set (V d)} (hd : 1 ≤ d) (hB : IsConvexBody B)
    {c : V d} (hs : ∀ x, x ∈ B ↔ c + c - x ∈ B) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (e : (ℝ × V d) ≃L[ℝ] V (d + 1)) (z : V (d + 1)) :
    MixBody volume ((fun x => z + e x) '' MonotoneFiber.frustum a B) := by
  have hm := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (V d))
  exact (WeightedAntitone.MixBody.frustum (symmetric_mix hd hB hs) ha).affine volume e z

/-- **Master Theorem 5 (`symmetric_monotone_fiber_mix`)**:
Every monotone concave fiber body `band [0, 1] B g 0` over ANY origin-symmetric
convex body `B = -B ⊂ V d` (`d ≥ 2`) with continuous, concave, nonincreasing
`g : [0, 1] → ℝ≥0` (`g 0 > 0`) is a full **`MixBody`**! -/
theorem symmetric_monotone_fiber_mix {B : Set (V d)} (hd : 2 ≤ d) (hB : IsConvexBody B)
    (hs : ∀ x, x ∈ B ↔ -x ∈ B)
    {g : ℝ → ℝ} (hc : ContinuousOn g (Icc (0 : ℝ) 1))
    (hv : ConcaveOn ℝ (Icc (0 : ℝ) 1) g) (hanti : AntitoneOn g (Icc (0 : ℝ) 1))
    (h0 : 0 < g 0) (h1 : 0 ≤ g 1)
    (e : (ℝ × V d) ≃L[ℝ] V (d + 1)) (z : V (d + 1)) :
    MixBody volume ((fun x => z + e x) '' band (Icc (0 : ℝ) 1) B g (fun _ => 0)) := by
  have hm := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (V d))
  have h0B : (0 : V d) ∈ B := by
    obtain ⟨y, hy⟩ := hB.2.2.mono interior_subset
    simpa using hB.2.1.midpoint_mem hy ((hs y).mp hy)
  have hmix := WeightedAntitone.MixBody.monotone_fiber hB h0B
    (symmetric_weighted_two hB hs) (by rw [finrank_euclideanSpace_fin]; exact hd)
    hc hv hanti h0 h1
  exact hmix.affine volume e z

/-! ## Section 4: Explicit Asymmetric All-Dimension Corollaries -/

/-- The `d`-dimensional cross-polytope (unit `ℓ₁`-ball) `{x : V d | ∑ i, |x i| ≤ 1}`. -/
def crossPolytope (d : ℕ) : Set (V d) := {x : V d | ∑ i : Fin d, |x i| ≤ 1}

lemma crossPolytope_body (d : ℕ) : IsConvexBody (crossPolytope d) := by
  refine ⟨?_, ?_, ?_⟩
  · have hclosed : IsClosed (crossPolytope d) :=
      isClosed_le (continuous_finsetSum _ fun i _ => continuous_abs.comp (EuclideanSpace.proj i).continuous)
        continuous_const
    have hbdd : Bornology.IsBounded (crossPolytope d) := by
      refine (Metric.isBounded_closedBall (x := (0 : V d)) (r := 1)).subset fun x hx => ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖x‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        calc ∑ i : Fin d, (x i) ^ 2
            ≤ ∑ i : Fin d, |x i| := Finset.sum_le_sum fun i _ => by
              have hle : |x i| ≤ 1 :=
                (Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)).trans hx
              rw [← sq_abs (x i)]; nlinarith [abs_nonneg (x i)]
          _ ≤ 1 := hx
      nlinarith [norm_nonneg x]
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  · intro x hx y hy a b ha hb hab
    change ∑ i : Fin d, |a * x i + b * y i| ≤ 1
    calc ∑ i : Fin d, |a * x i + b * y i|
        ≤ ∑ i : Fin d, (a * |x i| + b * |y i|) := Finset.sum_le_sum fun i _ => by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ = a * (∑ i : Fin d, |x i|) + b * (∑ i : Fin d, |y i|) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hb)
      _ = 1 := by linarith
  · refine ⟨0, mem_interior.mpr ⟨Metric.ball (0 : V d) ((d : ℝ) + 1)⁻¹, ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by positivity)⟩⟩
    intro x hx
    change ∑ i : Fin d, |x i| ≤ 1
    have hx' : ‖x‖ < ((d : ℝ) + 1)⁻¹ := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hcoord (i : Fin d) : |x i| ≤ ((d : ℝ) + 1)⁻¹ := by
      have := (Real.norm_eq_abs (x i)).symm.trans_le (PiLp.norm_apply_le x i)
      exact this.trans hx'.le
    calc ∑ i : Fin d, |x i|
        ≤ ∑ _ : Fin d, ((d : ℝ) + 1)⁻¹ := Finset.sum_le_sum fun i _ => hcoord i
      _ = (d : ℝ) * ((d : ℝ) + 1)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ 1 := by
          rw [mul_inv_le_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) + 1)]; linarith

lemma crossPolytope_sym (d : ℕ) (x : V d) : x ∈ crossPolytope d ↔ -x ∈ crossPolytope d := by
  simp [crossPolytope]

/-- Every `d`-dimensional cross-polytope (`ℓ₁`-ball, `d ≥ 1`) is a `MixBody`. -/
theorem l1_ball_mix {d : ℕ} (hd : 1 ≤ d) : MixBody volume (crossPolytope d) :=
  symmetric_mix hd (crossPolytope_body d) (c := 0) (by simpa using crossPolytope_sym d)

/-- **Asymmetric Cross-Polytope Cone (`l1_ball_cone_mix`)**:
For EVERY `d ≥ 1`, every cone/pyramid over the `d`-dimensional cross-polytope `ℓ₁`-ball
is an asymmetric `MixBody`, not `2`-mixable, and `Exact n` for all `n ≥ d + 2`! -/
theorem l1_ball_cone_mix {d : ℕ} (hd : 1 ≤ d)
    (e : (ℝ × V d) ≃L[ℝ] V (d + 1)) (z : V (d + 1)) :
    let K := (fun x => z + e x) '' pyramid (crossPolytope d)
    MixBody volume K ∧ IsConvexBody K ∧ Asymmetric K ∧
      ¬ CompletelyMixable 2 (uniformOn K) ∧ ∀ n : ℕ, d + 2 ≤ n → Exact n K :=
  symmetric_cone_mix hd (crossPolytope_body d) (c := 0) (by simpa using crossPolytope_sym d) e z

/-- **Asymmetric Cross-Polytope Dome (`l1_ball_dome_mix`)**:
For EVERY `d ≥ 2`, the curved dome `{(t, y) : t ∈ [0, 1], ∑ |y_j| ≤ √(1 - t)}` over
the `d`-dimensional cross-polytope is a full `MixBody`! -/
theorem l1_ball_dome_mix {d : ℕ} (hd : 2 ≤ d)
    (e : (ℝ × V d) ≃L[ℝ] V (d + 1)) (z : V (d + 1)) :
    MixBody volume ((fun x => z + e x) ''
      band (Icc (0 : ℝ) 1) (crossPolytope d) (fun t => Real.sqrt (1 - t)) (fun _ => 0)) := by
  have hcont : ContinuousOn (fun t : ℝ => Real.sqrt (1 - t)) (Icc 0 1) :=
    (by fun_prop : Continuous fun t : ℝ => Real.sqrt (1 - t)).continuousOn
  have hanti : AntitoneOn (fun t : ℝ => Real.sqrt (1 - t)) (Icc 0 1) :=
    fun _ _ _ _ hle => Real.sqrt_le_sqrt (by linarith)
  have hconc : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t : ℝ => Real.sqrt (1 - t)) := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    have h1y : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
    have hlin : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by nlinarith
    change a * Real.sqrt (1 - x) + b * Real.sqrt (1 - y) ≤ Real.sqrt (1 - (a * x + b * y))
    rw [hlin]
    have hnn : 0 ≤ a * Real.sqrt (1 - x) + b * Real.sqrt (1 - y) := by positivity
    refine (Real.le_sqrt hnn (by positivity)).mpr ?_
    have hsq : (a * Real.sqrt (1 - x) + b * Real.sqrt (1 - y)) ^ 2 =
        a ^ 2 * (1 - x) + b ^ 2 * (1 - y) + 2 * a * b * (Real.sqrt (1 - x) * Real.sqrt (1 - y)) := by
      rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt h1x, Real.sq_sqrt h1y]; ring
    have hgm : 2 * Real.sqrt (1 - x) * Real.sqrt (1 - y) ≤ (1 - x) + (1 - y) := by
      have h0 := sq_nonneg (Real.sqrt (1 - x) - Real.sqrt (1 - y))
      rw [sub_sq, Real.sq_sqrt h1x, Real.sq_sqrt h1y] at h0; linarith
    have hab' : 0 ≤ a * b := mul_nonneg ha hb
    nlinarith [hsq, hgm, mul_le_mul_of_nonneg_left hgm hab']
  exact symmetric_monotone_fiber_mix hd (crossPolytope_body d) (crossPolytope_sym d)
    hcont hconc hanti (by norm_num) (by norm_num) e z

/-- **Difference-Body `MixBody` Theorem (`difference_body_mix`)**:
For EVERY `d ≥ 1` and EVERY compact convex body `A ⊂ V d`, its difference body
`A - A` is a full `MixBody`! -/
theorem difference_body_mix {d : ℕ} (hd : 1 ≤ d) {A : Set (V d)} (hA : IsConvexBody A) :
    MixBody volume (A - A) := by
  have hcomp : IsCompact (A - A) := by
    have heq : A - A = (fun p : V d × V d => p.1 - p.2) '' (A ×ˢ A) := by
      ext x; simp [Set.mem_sub]
    rw [heq]
    exact (IsCompact.prod hA.1 hA.1).image continuous_sub
  have hconv : Convex ℝ (A - A) := hA.2.1.sub hA.2.1
  have hint : (interior (A - A)).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hA.2.2
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
    refine ⟨0, mem_interior.mpr ⟨Metric.ball (0 : V d) r, ?_, Metric.isOpen_ball,
      Metric.mem_ball_self hr⟩⟩
    intro v hv
    have hx1 : x₀ + v ∈ A := hball (by simpa [Metric.mem_ball, dist_eq_norm] using hv)
    exact Set.sub_mem_sub hx1 (interior_subset hx₀) |> fun h => by simpa using h
  have hsym : ∀ x, x ∈ A - A ↔ -x ∈ A - A := by
    intro x; constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨b, hb, a, ha, by change b - a = -(a - b); abel⟩
    · rintro ⟨a, ha, b, hb, h⟩
      have h' : a - b = -x := h
      refine ⟨b, hb, a, ha, ?_⟩
      change b - a = x
      calc b - a = -(a - b) := by abel
        _ = -(-x) := by rw [h']
        _ = x := neg_neg x
  exact symmetric_mix hd ⟨hcomp, hconv, hint⟩ (c := 0) (by simpa using hsym)

/-- **Difference-Body Cone (`difference_body_cone_mix`)**:
For EVERY `d ≥ 1` and EVERY compact convex body `A ⊂ V d`, the cone/pyramid over
the difference body `A - A` is an asymmetric `MixBody`, not `2`-mixable, and
`Exact n` for ALL `n ≥ d + 2`! -/
theorem difference_body_cone_mix {d : ℕ} (hd : 1 ≤ d) {A : Set (V d)} (hA : IsConvexBody A)
    (e : (ℝ × V d) ≃L[ℝ] V (d + 1)) (z : V (d + 1)) :
    let K := (fun x => z + e x) '' pyramid (A - A)
    MixBody volume K ∧ IsConvexBody K ∧ Asymmetric K ∧
      ¬ CompletelyMixable 2 (uniformOn K) ∧ ∀ n : ℕ, d + 2 ≤ n → Exact n K := by
  have hDA : IsConvexBody (A - A) := (difference_body_mix hd hA).1
  have hsym : ∀ x, x ∈ A - A ↔ -x ∈ A - A := by
    intro x; constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨b, hb, a, ha, by change b - a = -(a - b); abel⟩
    · rintro ⟨a, ha, b, hb, h⟩
      have h' : a - b = -x := h
      refine ⟨b, hb, a, ha, ?_⟩
      change b - a = x
      calc b - a = -(a - b) := by abel
        _ = -(-x) := by rw [h']
        _ = x := neg_neg x
  exact symmetric_cone_mix hd hDA (c := 0) (by simpa using hsym) e z

end Unification
end Wang.Symmetric
