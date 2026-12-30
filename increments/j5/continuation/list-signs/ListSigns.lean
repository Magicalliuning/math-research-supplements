import ListWidth

/-! The signs of two linear combinations of fees choose which gaps
can be omitted in testing an arbitrary bill. The two lines in the
feasible cone come from the Li–Wang spectral reduction. -/
noncomputable section
open Set
namespace Qutrit.CommonList

def chooseA (b : Fees) (i : Fin 8) : Prop :=
  if b 6 ≤ b 0 + b 7 then i = 6 else i = 0 ∨ i = 7

def chooseB (b : Fees) (i : Fin 8) : Prop :=
  if b 1 + b 3 ≤ b 2 + b 4 then i = 1 ∨ i = 3 else i = 2 ∨ i = 4

def exceptTwo (i j : Fin 8) : Mask := {k | k ≠ i ∧ k ≠ j}

theorem edge_at (i : Fin 9) :
    Qutrit.edge i = if i.val = 0 ∨ i.val = 7 then 1 else 0 := by
  fin_cases i <;> rfl

theorem middle_at (i : Fin 9) :
    middle i = if i.val = 2 ∨ i.val = 4 then 1 else 0 := by
  fin_cases i <;> rfl

theorem slopeA (b : Fees) : surplus b Qutrit.edge = b 0 + b 7 - b 6 := by
  rw [surplus,bill_formula]
  norm_num [edge_at] <;> ring

theorem slopeB (b : Fees) : surplus b middle = b 2 + b 4 - (b 1 + b 3) := by
  rw [surplus,bill_formula]
  norm_num [middle_at] <;> ring

theorem choose_edge {b : Fees} {x : Spec} (hx : Feasible x) (hf : 0 < surplus b x) :
    ∃ y i, Feasible y ∧ 0 < surplus b y ∧ chooseA b i ∧ gap y i = 0 := by
  have hg (i) := gap_nn hx i
  have h₀ : 0 ≤ x 0 - x 1 := hg 0
  have h₆ : 0 ≤ x 6 - x 7 := hg 6
  have h₇ : 0 ≤ x 7 - x 8 := hg 7
  by_cases hs : b 6 ≤ b 0 + b 7
  · let t := x 6-x 7
    have h := edge_step hx t (by unfold t; linarith) (by unfold t; linarith) (by unfold t; linarith)
    refine ⟨_,6,h,?_,by simp [chooseA,hs],?_⟩
    · rw [linear_surplus,slopeA]
      exact add_pos_of_pos_of_nonneg hf (mul_nonneg h₆ (sub_nonneg.mpr hs))
    · change move x Qutrit.edge t 6 - move x Qutrit.edge t 7 = 0
      norm_num [move,edge_at,t] <;> ring
  let t := min (x 0-x 1) (x 7-x 8)
  have ht : 0 ≤ t := le_min h₀ h₇
  have ht₁ : t ≤ x 0-x 1 := min_le_left _ _
  have ht₂ : t ≤ x 7-x 8 := min_le_right _ _
  have h := edge_step hx (-t) (by linarith) (by linarith) (by linarith)
  have hp : 0 < surplus b (move x Qutrit.edge (-t)) := by
    rw [linear_surplus,slopeA]
    exact add_pos_of_pos_of_nonneg hf (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ht)
      (sub_nonpos.mpr (le_of_not_ge hs)))
  rcases min_choice (x 0-x 1) (x 7-x 8) with h₁|h₂
  · refine ⟨_,0,h,hp,by simp [chooseA,hs],?_⟩
    change move x Qutrit.edge (-t) 0 - move x Qutrit.edge (-t) 1 = 0
    norm_num [move,edge_at,t,h₁] <;> ring
  · refine ⟨_,7,h,hp,by simp [chooseA,hs],?_⟩
    change move x Qutrit.edge (-t) 7 - move x Qutrit.edge (-t) 8 = 0
    norm_num [move,edge_at,t,h₂] <;> ring

theorem edge_untouched {b : Fees} {i : Fin 8} (h : chooseA b i)
    (x : Spec) (t : ℝ) : gap (move x middle t) i = gap x i := by
  have hz : gap middle i = 0 := by
    unfold chooseA at h
    split at h
    · subst i; exact sub_self _
    · rcases h with rfl|rfl <;> exact sub_self _
  rw [gap_move,hz,mul_zero,add_zero]

theorem choose_middle {b : Fees} {x : Spec} (hx : Feasible x) (hf : 0 < surplus b x) :
    ∃ t j, Feasible (move x middle t) ∧ 0 < surplus b (move x middle t) ∧
      chooseB b j ∧ gap (move x middle t) j = 0 := by
  have h₁ : 0 ≤ x 1 - x 2 := gap_nn hx 1
  have h₂ : 0 ≤ x 2 - x 3 := gap_nn hx 2
  have h₃ : 0 ≤ x 3 - x 4 := gap_nn hx 3
  have h₄ : 0 ≤ x 4 - x 5 := gap_nn hx 4
  by_cases hs : b 1 + b 3 ≤ b 2 + b 4
  · let t := min (x 1-x 2) (x 3-x 4)
    have ht : 0 ≤ t := le_min h₁ h₃
    have ha : t ≤ x 1-x 2 := min_le_left _ _
    have hb : t ≤ x 3-x 4 := min_le_right _ _
    have h := mid_step hx t (by linarith) (by linarith) (by linarith) (by linarith)
    have hp : 0 < surplus b (move x middle t) := by
      rw [linear_surplus,slopeB]
      exact add_pos_of_pos_of_nonneg hf (mul_nonneg ht (sub_nonneg.mpr hs))
    rcases min_choice (x 1-x 2) (x 3-x 4) with he|he
    · refine ⟨t,1,h,hp,by simp [chooseB,hs],?_⟩
      change move x middle t 1 - move x middle t 2 = 0
      norm_num [move,middle_at,t,he] <;> ring
    · refine ⟨t,3,h,hp,by simp [chooseB,hs],?_⟩
      change move x middle t 3 - move x middle t 4 = 0
      norm_num [move,middle_at,t,he] <;> ring
  let t := min (x 2-x 3) (x 4-x 5)
  have ht : 0 ≤ t := le_min h₂ h₄
  have ha : t ≤ x 2-x 3 := min_le_left _ _
  have hb : t ≤ x 4-x 5 := min_le_right _ _
  have h := mid_step hx (-t) (by linarith) (by linarith) (by linarith) (by linarith)
  have hp : 0 < surplus b (move x middle (-t)) := by
    rw [linear_surplus,slopeB]
    exact add_pos_of_pos_of_nonneg hf (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ht)
      (sub_nonpos.mpr (le_of_not_ge hs)))
  rcases min_choice (x 2-x 3) (x 4-x 5) with he|he
  · refine ⟨-t,2,h,hp,by simp [chooseB,hs],?_⟩
    change move x middle (-t) 2 - move x middle (-t) 3 = 0
    norm_num [move,middle_at,t,he] <;> ring
  · refine ⟨-t,4,h,hp,by simp [chooseB,hs],?_⟩
    change move x middle (-t) 4 - move x middle (-t) 5 = 0
    norm_num [move,middle_at,t,he] <;> ring

theorem sign_iff (b : Fees) :
    Valid b ↔ ∀ i j, chooseA b i → chooseB b j → ValidOn (exceptTwo i j) b := by
  constructor
  · exact fun h _ _ _ _ x hx _ => h x hx
  intro h
  by_contra hn
  unfold Valid at hn
  push Not at hn
  obtain ⟨x,hx,hf⟩ := hn
  obtain ⟨y,i,hy,hp,hi,hg⟩ := choose_edge hx (show 0 < surplus b x from sub_pos.mpr hf)
  obtain ⟨t,j,hz,hq,hj,hj'⟩ := choose_middle hy hp
  apply (sub_pos.mp hq).not_ge
  apply h i j hi hj _ hz
  intro k hk
  change gap (move y middle t) k = 0
  by_cases he : k = i
  · subst k; rw [edge_untouched hi,hg]
  have he' : k = j := by by_contra hh;exact hk ⟨he,hh⟩
  rwa [he']

#print axioms slopeA
#print axioms slopeB
#print axioms choose_edge
#print axioms choose_middle
#print axioms sign_iff
end Qutrit.CommonList
