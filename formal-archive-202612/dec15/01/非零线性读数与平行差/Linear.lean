import Mathlib

namespace E86Linear

theorem extend_cancel {K : Type*} [Field K] (c x y z : K)
    (hc : c ≠ 0) (hx : c*x+z=0) (hy : c*y+z=0) :
    x=y := by
  exact mul_left_cancel₀ hc (add_right_cancel (hx.trans hy.symm))

theorem plus_difference {K : Type*} [Field K] (a b c d : K) :
    (a+b)/2 - (c+d)/2 = (a+b-c-d)/2 := by ring

theorem coefficient_sum {ι K : Type*} [Field K] (A : Finset ι)
    (c x : ι → K) (y : K)
    (h : ∀ i ∈ A, c i ≠ 0 → x i = y)
    (hn : ∑ i ∈ A, c i ≠ 0)
    (hz : ∑ i ∈ A, c i*x i = 0) : y = 0 := by
  apply (mul_eq_zero.mp (show (∑ i ∈ A, c i)*y=0 from ?_)).resolve_left hn
  rw [Finset.sum_mul]
  refine Eq.trans (Finset.sum_congr rfl ?_) hz
  intro i hi
  by_cases hc : c i = 0
  · simp [hc]
  · rw [h i hi hc]

theorem survive {ι : Type*} [DecidableEq ι] (E J : Finset ι) (a b : ℕ)
    (ha : a ≤ J.card) (hb : b ≤ (E \ J).card) :
    ∃ S B : Finset ι, S ⊆ J ∧ B ⊆ E \ J ∧ S.card=a ∧ B.card=b ∧ Disjoint S B := by
  obtain ⟨S,hS,hc⟩ := Finset.exists_subset_card_eq ha
  obtain ⟨B,hB,hd⟩ := Finset.exists_subset_card_eq hb
  refine ⟨S,B,hS,hB,hc,hd,Finset.disjoint_left.mpr ?_⟩
  intro i hi hj
  exact (Finset.mem_sdiff.mp (hB hj)).2 (hS hi)

theorem mode_gap (j k a b : ℕ) (h : a ≤ j → b ≤ k → False) :
    j<a ∨ k<b := by
  by_cases hj : a ≤ j
  · exact Or.inr (lt_of_not_ge (h hj))
  · exact Or.inl (lt_of_not_ge hj)

theorem translated_distribution {K : Type*} [AddCommGroup K]
    (p r : K → ℝ) (v w : K) (hv : p v ≠ 0) (hw : p w ≠ 0)
    (h : ∀ u k, p u*(p (u-k)-r k)=0) (x : K) :
    p (x+(w-v)) = p x := by
  have ha := sub_eq_zero.mp ((mul_eq_zero.mp (h v (v-x))).resolve_left hv)
  have hb := sub_eq_zero.mp ((mul_eq_zero.mp (h w (v-x))).resolve_left hw)
  rw [show w-(v-x)=x+(w-v) by abel] at hb
  rw [show v-(v-x)=x by abel] at ha
  exact hb.trans ha.symm

theorem period_nat {K : Type*} [Ring K] (p : K → ℝ)
    (d : K) (h : ∀ x, p (x+d)=p x) (x : K) (n : ℕ) :
    p (x+n*d)=p x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, h, ih]

theorem field_period {l : ℕ} [Fact l.Prime] (p : ZMod l → ℝ)
    (d : ZMod l) (hd : d ≠ 0) (h : ∀ x, p (x+d)=p x) (x y : ZMod l) :
    p y=p x := by
  have a := period_nat p d h x ((y-x)/d).val
  rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hd] at a
  rwa [show x + (y-x)=y by abel] at a

theorem missing_value {l : ℕ} [Fact l.Prime] (p r : ZMod l → ℝ)
    (h : ∀ u k, p u*(p (u-k)-r k)=0) (z : ZMod l) (hz : p z=0)
    (v w : ZMod l) (hv : p v ≠ 0) (hw : p w ≠ 0) : w=v := by
  by_contra he
  exact hv ((field_period p (w-v) (sub_ne_zero.mpr he)
    (translated_distribution p r v w hv hw h) v z).symm.trans hz)

theorem exclusion (a b : ℕ) (ha : a ≤ 2) (hb : b ≤ 2)
    (h : ¬(a=2 ∧ b=2)) :
    ((a:ℤ)-b > 0 → b ≤ 1) ∧ ((a:ℤ)-b ≤ 0 → a ≤ 1) := by omega

theorem exact_mod (a b l : ℤ) (ha : -2 ≤ a ∧ a ≤ 2)
    (hb : -2 ≤ b ∧ b ≤ 2) (hl : 7 ≤ l) (hd : l ∣ (a-b)) : a=b := by
  obtain ⟨k,hk⟩ := hd
  rcases lt_trichotomy k 0 with h|h|h
  · have hu : k ≤ -1 := by omega
    nlinarith
  · rw [h, mul_zero] at hk
    omega
  · have hu : 1 ≤ k := by omega
    nlinarith

theorem difference_range (a b : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) :
    -2 ≤ (a:ℤ)-b ∧ (a:ℤ)-b ≤ 2 := by omega

theorem four_atom (a b c d : Bool) :
    ((a.toNat+b.toNat:ℕ) : ℤ) - (c.toNat+d.toNat:ℕ) ≤ 2 := by
  revert a b c d
  decide

end E86Linear
#print axioms E86Linear.extend_cancel
#print axioms E86Linear.plus_difference
#print axioms E86Linear.coefficient_sum
#print axioms E86Linear.survive
#print axioms E86Linear.mode_gap
#print axioms E86Linear.translated_distribution
#print axioms E86Linear.period_nat
#print axioms E86Linear.field_period
#print axioms E86Linear.missing_value
#print axioms E86Linear.exclusion
#print axioms E86Linear.exact_mod
#print axioms E86Linear.difference_range
#print axioms E86Linear.four_atom
