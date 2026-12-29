import IntervalMix

/- Select upper endpoints, then shorten intervals from the left so their
lengths sum to twice the excess without violating the polygon condition. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace SimplexCone

variable {k : ℕ} {T u x y : ℝ}

lemma upper_endpoints (k : ℕ) (hT : 1 ≤ (k:ℝ)*u) (hx : x ∈ Icc 0 (2*u))
    (hy : y ∈ Icc (2*u) 1) :
    ∃ b : Vec k, (∀ i, b i = x ∨ b i = y) ∧
      (k:ℝ)*u ≤ ∑ i, b i ∧ ∑ i, b i ≤ 2*((k:ℝ)*u) := by
  let P := fun j : ℕ => (k:ℝ)*x + j*(y-x) ≤ 2*((k:ℝ)*u)
  have h0 : P 0 := by
    unfold P
    simp only [Nat.cast_zero, zero_mul, add_zero]
    linarith [mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg (α := ℝ) k)]
  let r := Nat.findGreatest P k
  have hr : r ≤ k := Nat.findGreatest_le k
  have hpr : P r := Nat.findGreatest_spec (Nat.zero_le k) h0
  have hlow : (k:ℝ)*u ≤ (k:ℝ)*x + r*(y-x) := by
    rcases hr.eq_or_lt with h|h
    · rw [h]
      linarith [mul_le_mul_of_nonneg_left hy.1 (Nat.cast_nonneg (α := ℝ) k)]
    · have ht : ¬P (r+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self r) h
      simp only [P, Nat.cast_add, Nat.cast_one, not_le] at ht
      linarith [hx.1,hy.2]
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin k))) (n := r) (by simpa using hr)
  let b : Vec k := fun i => x + if i ∈ s then y-x else 0
  have he : ∑ i, b i = (k:ℝ)*x + r*(y-x) := by
    simp only [b, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, hs, nsmul_eq_mul]
  refine ⟨b, ?_, he.symm ▸ hlow, he.symm ▸ (show (k:ℝ)*x+r*(y-x) ≤ _ from hpr)⟩
  intro i
  by_cases e : i ∈ s <;> simp [b,e]

lemma clipped_sum {e : ℝ} (he : 0 ≤ e) (b : Vec k) (hb : ∀ i, 0 ≤ b i)
    (s : Finset (Fin k)) (h : e ≤ ∑ i ∈ s, b i) :
    e ≤ ∑ i ∈ s, min (b i) e := by
  by_cases h' : ∀ i ∈ s, b i ≤ e
  · exact h.trans_eq (Finset.sum_congr rfl fun i hi => (min_eq_left (h' i hi)).symm)
  push Not at h'
  obtain ⟨i,hi,hgt⟩ := h'
  exact (min_eq_right hgt.le).symm.trans_le
    (Finset.single_le_sum (f := fun j => min (b j) e) (fun j _ => le_min (hb j) he) hi)

lemma capacity (hT : 1 ≤ T) (b : Vec k) (hb : ∀ i, b i ∈ Icc (0:ℝ) 1)
    (hlo : T ≤ ∑ i, b i) (hhi : ∑ i, b i ≤ 2*T) :
    2*((∑ i, b i)-T) ≤ ∑ i, min (b i) ((∑ i, b i)-T) := by
  let e := (∑ i, b i)-T
  have he : 0 ≤ e := sub_nonneg.mpr hlo
  by_cases h : ∀ i, b i ≤ e
  · exact (show 2*e ≤ ∑ i, b i by unfold e; linarith).trans_eq
      (Finset.sum_congr rfl fun i _ => (min_eq_left (h i)).symm)
  push Not at h
  obtain ⟨i,hi⟩ := h
  have htail : e ≤ ∑ j ∈ Finset.univ.erase i, b j := by
    unfold e
    linarith [Finset.sum_erase_add Finset.univ b (Finset.mem_univ i), (hb i).2]
  change 2*e ≤ ∑ j, min (b j) e
  rw [← Finset.add_sum_erase _ (fun j => min (b j) e) (Finset.mem_univ i),
    min_eq_right hi.le, two_mul]
  exact add_le_add le_rfl (clipped_sum he b (fun j => (hb j).1) _ htail)

lemma choose_lengths (hT : 1 ≤ T) (b : Vec k) (hb : ∀ i, b i ∈ Icc (0:ℝ) 1)
    (hlo : T ≤ ∑ i, b i) (hhi : ∑ i, b i ≤ 2*T) :
    ∃ w : Vec k, (∀ i, w i ∈ Icc (0:ℝ) (min (b i) ((∑ i, b i)-T))) ∧
      ∑ i, w i = 2*((∑ i, b i)-T) := by
  let e := (∑ i, b i)-T
  let v : Vec k := fun i => min (b i) e
  have he : 0 ≤ e := sub_nonneg.mpr hlo
  have hv (i) : 0 ≤ v i := le_min (hb i).1 he
  have hc : 2*e ≤ ∑ i, v i := capacity hT b hb hlo hhi
  rcases he.eq_or_lt with hz|hp
  · refine ⟨0,fun i => ⟨le_rfl,hv i⟩,?_⟩
    change ∑ _i : Fin k, (0:ℝ) = 2*e
    rw [← hz, Finset.sum_const_zero, mul_zero]
  · have hp' := lt_of_lt_of_le (show 0 < 2*e by positivity) hc
    let a := 2*e / (∑ i, v i)
    have ha : 0 ≤ a := div_nonneg (by positivity) hp'.le
    have ha' : a ≤ 1 := (div_le_one hp').mpr hc
    refine ⟨fun i => a * v i, fun i =>
      ⟨mul_nonneg ha (hv i),mul_le_of_le_one_left (hv i) ha'⟩,?_⟩
    rw [← Finset.mul_sum, show a * ∑ i, v i = 2*e from div_mul_cancel₀ _ hp'.ne']

end SimplexCone
