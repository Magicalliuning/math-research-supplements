import Mathlib

namespace Erdos564PlaneLift

/-- A common auxiliary pair cancels when the two square tests hold. -/
theorem shared_pair {V : Type*} [AddCommGroup V] (a b c d x y : V)
    (two : ∀ z : V, z + z = 0)
    (first : a+b+x+y = 0) (second : c+d+x+y = 0) :
    a+b+c+d = 0 := by
  calc
    a+b+c+d = (a+b+x+y)+(c+d+x+y)-(x+x)-(y+y) := by abel
    _ = 0 := by rw [first, second, two x, two y]; simp

/-- Two alternative completions of a triple agree in an affine plane system. -/
theorem unique_fourth {V : Type*} [AddCommGroup V] (x y z a b : V)
    (h₁ : x+y+z+a=0) (h₂ : x+y+z+b=0) : a=b := by
  exact add_left_cancel (h₁.trans h₂.symm)

/-- Losses on shared blocks charge both kinds of internal changes. -/
theorem distance_stability (common recovered removed switches κ : ℝ)
    (k0 : 0 ≤ κ) (k1 : κ ≤ 1)
    (recover : recovered ≤ κ*common) (remove : removed ≤ κ*common) :
    switches + (1-κ)/(1+κ)*(common+removed) ≤ switches+common-recovered := by
  have positive : 0 < 1+κ := by linarith
  have bound := mul_le_mul_of_nonneg_left remove (sub_nonneg.mpr k1)
  have gain := mul_le_mul_of_nonneg_left recover positive.le
  have step : (1-κ)*(common+removed)/(1+κ) ≤ common-recovered := by
    apply (div_le_iff₀ positive).mpr
    nlinarith
  rw [div_mul_eq_mul_div]
  nlinarith

/-- If three frozen faces demand a colour, completing to two faces of that
colour is impossible. Conversely the other two inequalities allow a fill. -/
theorem balanced_completion (red blue : ℕ) :
    (∃ r b : ℕ, red+r=2 ∧ blue+b=2 ∧ r+b=4-red-blue) ↔
      red ≤ 2 ∧ blue ≤ 2 := by
  constructor
  · rintro ⟨r,b,hr,hb,_⟩
    omega
  · rintro ⟨hr,hb⟩
    exact ⟨2-red,2-blue,by omega,by omega,by omega⟩

/-- Distinct prescribed faces in distinct blocks can be assigned arbitrary
colours using one common complement bit per block, for every template. -/
theorem prescribe_faces {Face Block : Type*} [Nonempty Face] (block : Face → Block)
    (distinct : Function.Injective block) (template desired : Face → Bool) :
    ∃ phase : Block → Bool, ∀ x, (template x ^^ phase (block x)) = desired x := by
  classical
  refine ⟨fun b => template (Function.invFun block b) ^^ desired (Function.invFun block b), ?_⟩
  intro x
  dsimp only
  rw [Function.leftInverse_invFun distinct x]
  cases template x <;> cases desired x <;> rfl

/-- The two layers of a monochromatic set give an upper bound on its size. -/
theorem two_layers_capacity {α : Type*} (S : Finset α) (p : α → Prop) [DecidablePred p]
    (red blue : ℕ) (h₁ : (S.filter p).card ≤ red)
    (h₂ : (S.filter (fun x => ¬ p x)).card ≤ blue) : S.card ≤ red + blue := by
  rw [← Finset.card_filter_add_card_filter_not (s := S) p]
  exact Nat.add_le_add h₁ h₂

#print axioms shared_pair
#print axioms unique_fourth
#print axioms distance_stability
#print axioms balanced_completion
#print axioms prescribe_faces
#print axioms two_layers_capacity

end Erdos564PlaneLift
