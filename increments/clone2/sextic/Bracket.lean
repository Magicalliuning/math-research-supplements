import sextic.Discriminant
noncomputable section
namespace Clone2.Sextic
open Finset

variable {I : Type} [Fintype I] {B : ℝ} {u t : I → ℝ}

/-- Zero first moment leaves no active mass. -/
theorem no_mass (hu : ∀ i, 0 ≤ u i) (ht : ∀ i, 0 < t i)
    (h : (data B u t).d1 = 0) : actual B u t = B := by
  have he i : u i = 0 := by
    have ha := (sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hu j) (pow_nonneg (ht j).le 1))).mp h i (mem_univ _)
    exact (mul_eq_zero.mp ha).resolve_right (pow_ne_zero _ (ht i).ne')
  simp [actual,he]

theorem degenerate (hu : ∀ i, 0 ≤ u i) (ht : ∀ i, 0 < t i)
    (h : (data B u t).det = 0) :
    (data B u t).d1 * actual B u t = (data B u t).d1*B-(data B u t).d0^2 := by
  have hp : pairs u t 1 = 0 := by
    rw [pair_identity,show mom u t 1*mom u t (1+2)-mom u t (1+1)^2 = 0 from h,mul_zero]
  have hu' (i) : 0 ≤ invW u t i := div_nonneg (hu i) (ht i).le
  have he : pairs (invW u t) t 1 = pairs u t 0 := by
    rw [pair_identity, pair_identity, shifted u ht 2, shifted u ht 1, shifted u ht 0]
  have hf := flat hu' ht (he.trans (flat hu ht hp))
  rw [pair_identity,shifted u ht 1,shifted u ht 0] at hf
  have hk : mom (invW u t) t 0 = ∑ i,u i/t i := by simp [mom,invW]
  rw [hk] at hf
  simp only [actual,data]
  linarith only [hf]

theorem sharp_small_support (hu : ∀ i, 0 ≤ u i) (ht : ∀ i, 0 < t i)
    (h : triples (invW u t) t = 0) : (data B u t).passes ↔ actual B u t ≤ 0 := by
  have reg := regular B hu ht
  unfold Data.passes
  split_ifs with he hd
  · rw [no_mass hu ht he];rfl
  · have ht' : actual B u t ≤ 0 ↔ (data B u t).d1 * actual B u t ≤ (data B u t).d1 * 0 :=
      (mul_le_mul_iff_right₀ (lt_of_le_of_ne reg.1 (Ne.symm he))).symm
    rw [ht',degenerate hu ht hd]
    simp only [data,mul_zero,sub_nonpos]
  · have hv := lt_of_le_of_ne reg.2.1 (Ne.symm hd)
    rw [third B u ht] at h
    have hp : (data B u t).numerator = (data B u t).det*actual B u t := by linarith
    rw [hp]
    exact ⟨fun he => nonpos_of_mul_nonpos_right he hv, fun he =>
      mul_nonpos_of_nonneg_of_nonpos hv.le he⟩

theorem three_atoms (hu : ∀ i, 0 ≤ u i) (ht : ∀ i, 0 < t i)
    (h : ¬(data B u t).passes) (he : actual B u t ≤ 0) :
    ∃ i j k, 0 < u i ∧ 0 < u j ∧ 0 < u k ∧
      t i ≠ t j ∧ t j ≠ t k ∧ t k ≠ t i := by
  by_contra! bad
  have hz : triples (invW u t) t = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
    by_cases hi : u i = 0
    · simp [invW,hi]
    by_cases hj : u j = 0
    · simp [invW,hj]
    by_cases hk : u k = 0
    · simp [invW,hk]
    by_cases hij : t i = t j
    · simp [vand,hij]
    by_cases hjk : t j = t k
    · simp [vand,hjk]
    have hki := bad i j k (lt_of_le_of_ne (hu i) (Ne.symm hi))
      (lt_of_le_of_ne (hu j) (Ne.symm hj)) (lt_of_le_of_ne (hu k) (Ne.symm hk)) hij hjk
    simp [vand,hki]
  exact h ((sharp_small_support hu ht hz).mpr he)

theorem triple_compare (hu : ∀ i, 0 ≤ u i) {l r : ℝ} (hl : 0 < l)
    (hlo : ∀ i, l ≤ t i) (hhi : ∀ i, t i ≤ r) :
    l^3 * triples (invW u t) t ≤ triples u t ∧
    triples u t ≤ r^3 * triples (invW u t) t := by
  have ht i := hl.trans_le (hlo i)
  have hv i : 0 ≤ invW u t i := div_nonneg (hu i) (ht i).le
  have hi i : t i * invW u t i = u i := mul_div_cancel₀ _ (ht i).ne'
  have aux (i j k : I) (a : ℝ) :
      (t i*t j*t k)*(invW u t i * invW u t j * invW u t k * a) = u i * u j * u k * a := by
    calc
      _ = (t i*invW u t i)*(t j*invW u t j)*(t k*invW u t k)*a := by ring
      _ = _ := by rw [hi,hi,hi]
  simp only [triples,Finset.mul_sum]
  constructor
  · refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
    rw [← aux i j k]
    apply mul_le_mul_of_nonneg_right
    · rw [show l^3 = l*l*l by ring]
      exact mul_le_mul (mul_le_mul (hlo i) (hlo j) hl.le (ht i).le) (hlo k) hl.le
        (mul_pos (ht i) (ht j)).le
    · exact mul_nonneg (mul_nonneg (mul_nonneg (hv i) (hv j)) (hv k)) (sq_nonneg _)
  · refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
    rw [← aux i j k]
    apply mul_le_mul_of_nonneg_right
    · have hr := (ht i).trans_le (hhi i)
      rw [show r^3 = r*r*r by ring]
      exact mul_le_mul (mul_le_mul (hhi i) (hhi j) (ht j).le hr.le) (hhi k) (ht k).le
        (mul_pos hr hr).le
    · exact mul_nonneg (mul_nonneg (mul_nonneg (hv i) (hv j)) (hv k)) (sq_nonneg _)

theorem seventh {l r : ℝ} (hu : ∀ i, 0 ≤ u i) (hl : 0 < l) (hr : 0 < r)
    (hlo : ∀ i, l ≤ t i) (hhi : ∀ i, t i ≤ r) (h : 0 < (data B u t).det) :
    (6*r^3*(data B u t).numerator ≤ triples u t → actual B u t ≤ 0) ∧
    (triples u t < 6*l^3*(data B u t).numerator → 0 < actual B u t) := by
  obtain ⟨lo,hi⟩ := triple_compare hu hl hlo hhi
  have ht i := hl.trans_le (hlo i)
  constructor
  · intro hb
    by_contra! hp
    have he := (gain ht h).mp hp
    linarith only [hb,hi,mul_lt_mul_of_pos_left he (pow_pos hr 3)]
  · intro hb
    apply (gain ht h).mpr
    apply (mul_lt_mul_iff_right₀ (pow_pos hl 3)).mp
    linarith only [lo,hb]

end Clone2.Sextic
