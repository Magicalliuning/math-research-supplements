import ListInterval
import ListSpectral

/-! A common parameter from pairwise projections at ranks 1, 7 and 8.
For the spectral family compare Pei Li and Bang-Hai Wang, supplement,
the affine endpoint argument for 1611. This proof uses witness prices. -/
noncomputable section
open Set
namespace Qutrit.CommonList

def ranks17 : Mask := {i | i = 0 ∨ i = 6}
def ranks18 : Mask := {i | i = 0 ∨ i = 7}
def ranks78 : Mask := {i | i = 6 ∨ i = 7}

theorem sub17 : ranks17 ⊆ endRanks := by rintro i (rfl|rfl) <;> simp [endRanks]
theorem sub18 : ranks18 ⊆ endRanks := by rintro i (rfl|rfl) <;> simp [endRanks]
theorem sub78 : ranks78 ⊆ endRanks := by rintro i (rfl|rfl) <;> simp [endRanks]

theorem restrict_valid {R S : Mask} (hr : R ⊆ S) {b : Fees} (h : ValidOn S b) :
    ValidOn R b := by
  intro x hx hm
  exact h x hx fun i hi => hm i fun h' => hi (hr h')

def inside (t x y : ℝ) : Prop := min x y ≤ t ∧ t ≤ max x y

theorem median_three (x y z : ℝ) :
    ∃ t, inside t x y ∧ inside t x z ∧ inside t y z := by
  refine ⟨max (min x y) (max (min x z) (min y z)), ?_, ?_, ?_⟩
  · refine ⟨le_max_left _ _, max_le ?_ (max_le ?_ ?_)⟩
    · exact (min_le_left _ _).trans (le_max_left _ _)
    · exact (min_le_left _ _).trans (le_max_left _ _)
    · exact (min_le_left _ _).trans (le_max_right _ _)
  · refine ⟨(le_max_left _ _).trans (le_max_right _ _),max_le ?_ (max_le ?_ ?_)⟩
    · exact (min_le_left _ _).trans (le_max_left _ _)
    · exact (min_le_left _ _).trans (le_max_left _ _)
    · exact (min_le_right _ _).trans (le_max_right _ _)
  · refine ⟨(le_max_right _ _).trans (le_max_right _ _),max_le ?_ (max_le ?_ ?_)⟩
    · exact (min_le_right _ _).trans (le_max_left _ _)
    · exact (min_le_right _ _).trans (le_max_right _ _)
    · exact (min_le_left _ _).trans (le_max_left _ _)

theorem inside_test {i : Fin 8} {b x y t : ℝ} (ht : 0 ≤ t)
    (hi : inside t x y) (hx : scalarTest i b x) (hy : scalarTest i b y) :
    scalarTest i b t := by
  rcases le_total x y with h|h
  · rw [inside,min_eq_left h,max_eq_right h] at hi
    exact scalar_between i b ht hi.1 hi.2 hx hy
  · rw [inside,min_eq_right h,max_eq_left h] at hi
    exact scalar_between i b ht hi.1 hi.2 hy hx

theorem end_pairwise (b : Fees) :
    ValidOn endRanks b ↔ ValidOn ranks17 b ∧ ValidOn ranks18 b ∧ ValidOn ranks78 b := by
  refine ⟨fun h => ⟨restrict_valid sub17 h,restrict_valid sub18 h,restrict_valid sub78 h⟩, ?_⟩
  rintro ⟨h₁,h₂,h₃⟩
  obtain ⟨x,hx,hx'⟩ := (end_iff sub17 b).mp h₁
  obtain ⟨y,hy,hy'⟩ := (end_iff sub18 b).mp h₂
  obtain ⟨z,_,hz'⟩ := (end_iff sub78 b).mp h₃
  obtain ⟨t,hxy,hxz,hyz⟩ := median_three x y z
  have ht := (le_min hx.1 hy.1).trans hxy.1
  apply (end_iff (Subset.refl endRanks) b).mpr
  refine ⟨t,⟨ht,hxy.2.trans (max_le hx.2 hy.2)⟩,?_⟩
  rintro i (rfl|rfl|rfl)
  · exact inside_test ht hxy (hx' 0 (Or.inl rfl)) (hy' 0 (Or.inl rfl))
  · exact inside_test ht hxz (hx' 6 (Or.inr rfl)) (hz' 6 (Or.inl rfl))
  · exact inside_test ht hyz (hy' 7 (Or.inr rfl)) (hz' 7 (Or.inr rfl))

theorem face_pairwise :
    OnFace (usesGaps endRanks) ↔
    OnFace (usesGaps ranks17) ∧ OnFace (usesGaps ranks18) ∧ OnFace (usesGaps ranks78) := by
  simp_rw [mask_iff,← exact_dual,end_pairwise]
  constructor
  · intro h
    exact ⟨fun V w ha => (h V w ha).1,fun V w ha => (h V w ha).2.1,
      fun V w ha => (h V w ha).2.2⟩
  · rintro ⟨h₁,h₂,h₃⟩ V w ha
    exact ⟨h₁ V w ha,h₂ V w ha,h₃ V w ha⟩

/-- At most one negative root. All intermediate prefixes are then
bounded by the first, and the three end tests already control the full
list. -/
theorem one_negative {w : Spec} (ho : Monotone w) (hw : 0 ≤ w 1)
    (h : ValidOn endRanks (prefixFee w)) : Valid (prefixFee w) := by
  obtain ⟨t,ht⟩ := (end_iff (Subset.refl endRanks) _).mp h
  obtain ⟨p,hp,hpos,hz,hdom⟩ := realize_end (Subset.refl endRanks) ht
  have hall : Valid (charge 5 6 p) := by
    intro x hx
    have hh := (halfForm_psd _ _ _).mp hx.2.2.1 p
    rw [halfForm_price,hp,mul_one] at hh
    exact sub_nonneg.mp hh
  refine valid_mono hall ?_
  intro i
  by_cases hi : 5 < i.val
  · have h7 : i = 6 ∨ i = 7 := by omega
    rcases h7 with rfl|rfl
    · exact hdom 6 (Or.inr (Or.inl rfl))
    · exact hdom 7 (Or.inr (Or.inr rfl))
  · have hfirst : prefixFee w i ≤ prefixFee w 0 := by
      rw [prefix_formula,prefix_formula,neg_le_neg_iff]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter] at hj ⊢
        exact ⟨hj.1, hj.2.trans (Nat.zero_le _)⟩
      · intro j _ hj
        have h1 : (1 : Fin 9) ≤ j := by
          simp only [Finset.mem_filter, Finset.mem_univ,true_and] at hj
          omega
        exact hw.trans (ho h1)
    have h₀ : prefixFee w 0 ≤ charge 5 6 p 0 := hdom 0 (Or.inl rfl)
    refine hfirst.trans (h₀.trans ?_)
    have h6 : i.val ≤ 5 := by omega
    have h₂ : 0 ≤ p 2 := hpos 2
    have h₀p : 0 ≤ p 0 := hpos 0
    have h₁p : 0 ≤ p 1 := hpos 1
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [charge,halfForm,step,hz] <;> nlinarith

#print axioms end_pairwise
#print axioms face_pairwise
#print axioms one_negative
end Qutrit.CommonList
