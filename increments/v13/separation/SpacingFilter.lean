import ProjectionCount

/-! Stable spacing in the original normalized coordinates, including
approximations whose own hull may have different faces and extreme points. -/
open V13.Orbit
noncomputable section
namespace V13.Separation

variable {ι : Type} {v w : ι → E} {r : ι} {δ : ℝ}

def spaced (v : ι → E) (r : ι) (δ : ℝ) :=
  ∃ f : Fin 8 → ι, f 0 = r ∧ ∀ (i j : Fin 8), j < i →
    1/2000 < taxi (v (f i)-v (f j)) + 6*δ

theorem coordDiff {a b c d : ℝ} (u : |a-b| ≤ δ) (z : |c-d| ≤ δ) :
    |a-c| ≤ |b-d|+2*δ := by
  have t := abs_sub (a-b) (c-d)
  rw [sub_sub_sub_comm] at t
  obtain ⟨u1,u2⟩ := abs_le.mp (t.trans (add_le_add u z))
  exact abs_le.mpr ⟨by linarith only [u1,neg_le_abs (b-d)],by linarith only [u2,le_abs_self (b-d)]⟩

theorem stableSpacing (g : admissibleOrder v r)
    (near : ∀ i j, |v i j-w i j| ≤ δ) : spaced w r δ := by
  obtain ⟨f,hr,_,strong⟩ := g
  refine ⟨f,hr,fun i j ji => ?_⟩
  have jmem : v (f j) ∈ before v f i := subset_convexHull ℝ _ ⟨j,ji,rfl⟩
  have h := strong i (ne_of_gt ((Fin.zero_le j).trans_lt ji)) _ jmem
  apply h.trans_le
  simp only [taxi,PiLp.sub_apply]
  have b (k : Fin 3) := coordDiff (near (f i) k) (near (f j) k)
  linarith only [b 0,b 1,b 2]

theorem differentLabels (h : spaced v r δ) (small : 0 ≤ δ ∧ δ ≤ 1/12000) :
    ∃ f : Fin 8 → ι, f 0 = r ∧ Function.Injective (v ∘ f) := by
  obtain ⟨f,hf,g⟩ := h
  have ne (i j : Fin 8) (lt : j < i) : v (f i) ≠ v (f j) := by
    intro e
    have t := g _ _ lt
    rw [e,sub_self] at t
    simp [taxi] at t
    linarith only [t,small.2]
  refine ⟨f,hf,fun i j e => ?_⟩
  exact le_antisymm (not_lt.mp fun z => ne i j z e) (not_lt.mp fun z => ne j i z e.symm)

theorem originalSpacing [Fintype ι] {p : ι → ι}
    (bx : box v r) (tree : rooted r p) (pass : ¬excludes v r p)
    (near : ∀ i j, |v i j-w i j| ≤ δ) : spaced w r δ :=
  stableSpacing (orderIfFeasible bx tree pass) near

end V13.Separation
#print axioms V13.Separation.stableSpacing
#print axioms V13.Separation.differentLabels
#print axioms V13.Separation.originalSpacing
