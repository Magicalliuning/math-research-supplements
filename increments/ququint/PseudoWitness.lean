import PseudoShared

/-!
# The row-Gram relaxation admits zero energy in the collision window
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset
namespace QuquintRelaxation
noncomputable section

abbrev Blocks := F2 → F2 → F2 → F2 → ℝ

/-- Four indices of the positive monomial in a real cross term. -/
def list4 (u w x y : F2) : List F2 := [x+w,x+u,y+w+u,y]

structure Relaxed (p : F2 → ℝ) (M : Blocks) : Prop where
  positive : ∀ x, 0 < p x
  total : ∑ x, p x = 1
  symmetric : ∀ u w x y, u ≠ 0 → w ≠ 0 → M u w x y = M u w y x
  diagonal : ∀ u w x, u ≠ 0 → w ≠ 0 →
    M u w x x = p (x+w) * p (x+u) * (p (x+w+u) * p x)
  psd : ∀ u w, u ≠ 0 → w ≠ 0 → ∀ f, 0 ≤ form (M u w) f
  tied : ∀ u w x y v t r s, u ≠ 0 → w ≠ 0 → v ≠ 0 → t ≠ 0 → x ≠ y → r ≠ s →
    (list4 u w x y).Perm (list4 v t r s) →
    (list4 u w y x).Perm (list4 v t s r) → M u w x y = M v t r s

def S := (univ : Finset F2).erase 0
def E (M : Blocks) := ∑ u ∈ S, ∑ w ∈ S, ∑ x, ∑ y, M u w x y
def C (p : F2 → ℝ) (u) := ∑ x, p (x+u) * p x
def V (p : F2 → ℝ) := 2 * ∑ u ∈ S, (C p u - (1-C p 0)/24)^2
def Dgap (p : F2 → ℝ) := 13/12 * (C p 0 - 1/25) * (37/325 - C p 0)

def model (u w x y : F2) := Y hot u w x y / (25+hot)^4

lemma count4 (u w x y z) : ((list4 u w x y).count z : ℝ) = plus u w x y z := by
  simp only [list4,List.count_cons,List.count_nil,beq_iff_eq,plus,a,b,δ]
  push_cast
  ring

theorem relaxed_model : Relaxed prob model := by
  have h0 : 0 ≤ hot := range_hot.1
  refine ⟨pos,normProb,?_,?_,?_,?_⟩
  · intro u w x y _ _
    rw [model,model,ySym]
  · intro u w x hu hw
    rw [model,yDiag hot u w x hu hw]
    unfold diag prob
    have he : 25 + hot ≠ 0 := by positivity
    field_simp
  · intro u w _ _ f
    have eq : form (model u w) f = form (Y hot u w) f / (25+hot)^4 := by
      unfold form model
      rw [sum_div]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_div]
      exact sum_congr rfl fun y _ => by ring
    rw [eq]
    exact div_nonneg (psd hot h0 range_hot.2 u w f) (by positivity)
  · intro u w x y v t r s _ _ _ _ hxy hrs e g
    have a : plus u w x y = plus v t r s := by
      funext z
      rw [← count4,← count4,List.perm_iff_count.mp e z]
    have b : plus u w y x = plus v t s r := by
      funext z
      rw [← count4,← count4,List.perm_iff_count.mp g z]
    rw [model,model,shared hot u w x y hxy, shared hot v t r s hrs,a,b]

theorem zeroEnergy : E model = 0 := by
  unfold E model
  simp_rw [← sum_div, yRows]
  simp

theorem separation :
    Relaxed prob model ∧ C prob 0 = 1/13 ∧ 1/25 < C prob 0 ∧ C prob 0 < 37/325 ∧
    V prob = 0 ∧ E model = 0 ∧ Dgap prob = 12/8125 ∧ V prob + E model < Dgap prob := by
  have c : C prob 0 = 1/13 := by rw [C,collision,if_pos rfl]
  have v : V prob = 0 := by
    unfold V
    rw [c]
    suffices h : (∑ u ∈ S, (C prob u - (1-1/13)/24)^2) = 0 by rw [h,mul_zero]
    exact sum_eq_zero fun u hu => by rw [C,collision,if_neg (mem_erase.mp hu).1]; norm_num
  refine ⟨relaxed_model,c,?_,?_,v,zeroEnergy,?_,?_⟩ <;> norm_num [Dgap,c,v,zeroEnergy]
end
end QuquintRelaxation
