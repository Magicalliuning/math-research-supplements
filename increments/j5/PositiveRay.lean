import Orthogonal
/-! White noise plus a pure projector. We use nonzero rescaling factors
even if some rows vanish. The pair-product bound corresponds to the
random-robustness criterion of Vidal and Tarrach. -/
noncomputable section
open Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder
namespace Qutrit

theorem place_one {a : Tri → LocalVec} (ha : ∑ i, smallOuter (a i) = 1) :
    (∑ i, place (a i) 1) = (1 : Op) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  have h := congrArg (fun M : LocalOp => M i k) ha
  simp only [Matrix.sum_apply, smallOuter, vecMulVec_apply, Pi.star_apply,
    Complex.star_def] at h
  rw [Matrix.sum_apply]
  change (∑ r, a r i * conj (a r k) * (1 : LocalOp) j l) = _
  rw [← Finset.sum_mul, h]
  by_cases h1 : i = k <;> by_cases h2 : j = l <;> simp [one_apply, h1,h2]

def factor (q : Tri → ℝ) (i : Tri) : ℝ := Real.sqrt (q i)

def scaledL (a : Tri → LocalVec) (q : Tri → ℝ) : Tri → LocalVec :=
  fun i => factor q i • a i

def scaledR (b : Tri → LocalVec) (q : Tri → ℝ) : Tri → LocalVec :=
  fun i => (factor q i)⁻¹ • b i

theorem factor_pos {q : Tri → ℝ} (hq : ∀ i, 0 < q i) (i : Tri) :
    0 < factor q i := Real.sqrt_pos.mpr (hq i)

theorem scaled_diag (a b : Tri → LocalVec) {q : Tri → ℝ} (hq : ∀ i, 0 < q i) :
    diagKet (scaledL a q) (scaledR b q) = diagKet a b := by
  have he (i : Tri) : productVec (scaledL a q i) (scaledR b q i) = productVec (a i) (b i) := by
    funext j
    change (factor q i • a i j.1) * ((factor q i)⁻¹ • b i j.2) = a i j.1 * b i j.2
    rw [smul_mul_assoc, mul_smul_comm, smul_inv_smul₀ (factor_pos hq i).ne']
  simp only [diagKet, he]

def allocation (q : Tri → ℝ) (t : ℝ) (i j : Tri) : ℝ :=
  if i = j then 0 else t * q i / q j

theorem scaled_off (a b : Tri → LocalVec) {q : Tri → ℝ} (hq : ∀ i, 0 < q i)
    (t : ℝ) (i j : Tri) :
    t • offPair (scaledL a q) (scaledR b q) i j =
    place (a i) (allocation q t i j • smallOuter (b j)) := by
  by_cases he : i = j
  · simp [allocation, offPair, he]
  simp only [offPair, allocation, if_neg he, scaledL, scaledR, scale_atom, map_smul, place_small,
    smul_smul, factor, mul_pow, inv_pow, Real.sq_sqrt (hq i).le, Real.sq_sqrt (hq j).le]
  rw [div_eq_mul_inv, mul_assoc]

theorem positive_ray_budget (a b : Tri → LocalVec)
    (ha : ∑ i, smallOuter (a i) = 1) (ho : OrthRows b) {t : ℝ} (ht : 0 ≤ t)
    (q : Tri → ℝ) (hq : ∀ i, 0 < q i)
    (h : ∀ i j, i ≠ j → t * q i * weight (b j) ≤ q j) :
    Sep (1 + t • outer (diagKet a b)) := by
  let T (i : Tri) := ∑ j, allocation q t i j • smallOuter (b j)
  have hp (i : Tri) : (1 - T i).PosSemidef := by
    apply orth_sum b ho (allocation q t i)
    · intro j
      rw [allocation]
      split
      · exact le_rfl
      · exact div_nonneg (mul_nonneg ht (hq i).le) (hq j).le
    · intro j
      rw [allocation]
      split
      · simp
      · rename_i he
        rw [div_mul_eq_mul_div, div_le_iff₀ (hq j), one_mul]
        exact h i j he
  have hr := Sep.sum (fun i => place (a i) (1 - T i)) fun i => sep_place _ (hp i)
  simp only [map_sub, Finset.sum_sub_distrib, place_one ha] at hr
  have hs := Sep.scale ht (phase_pair (scaledL a q) (scaledR b q))
  rw [scaled_diag a b hq,smul_add] at hs
  have he : t • (∑ i, ∑ j, offPair (scaledL a q) (scaledR b q) i j) =
      ∑ i, place (a i) (T i) := by
    simp only [T, map_sum, Finset.smul_sum, scaled_off a b hq]
  rw [he] at hs
  have hh := Sep.add hr hs
  convert hh using 1
  abel

theorem positive_ray (a b : Tri → LocalVec)
    (ha : ∑ i, smallOuter (a i) = 1) (ho : OrthRows b) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i j, i ≠ j → t^2 * weight (b i) * weight (b j) ≤ 1) :
    Sep (1 + t • outer (diagKet a b)) := by
  let q := fun i => max 1 (t * weight (b i))
  refine positive_ray_budget a b ha ho ht q (fun i => lt_of_lt_of_le zero_lt_one (le_max_left ..)) ?_
  intro i j hij
  unfold q
  rcases max_choice (1 : ℝ) (t * weight (b i)) with he|he
  · rw [he,mul_one]; exact le_max_right ..
  · rw [he]
    apply le_trans _ (le_max_left 1 _)
    linarith [h i j hij]

theorem positive_endpoint (v : Ket) (hm : mass v = 1) :
    Sep (1 + (2 : ℝ) • outer v) := by
  obtain ⟨a,b,he,ha,ho,hs⟩ := rows_exist v hm
  rw [← he]
  apply positive_ray _ _ ha ho (by norm_num)
  intro i j hij
  have hij' : weight (b i) + weight (b j) ≤ 1 := by
    rw [← hs]
    have hu : ({i,j} : Finset Tri) ⊆ Finset.univ := Finset.subset_univ _
    have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => weight (b k)) hu
      (fun k _ _ => weight_nn _)
    simpa [hij] using hh
  nlinarith [sq_nonneg (weight (b i) - weight (b j)), weight_nn (b i), weight_nn (b j)]

#print axioms positive_ray
#print axioms positive_endpoint
end Qutrit
