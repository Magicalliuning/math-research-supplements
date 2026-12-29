import Curl

/-!
Integration of a compact divergence-free correction on a dual rectangle.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
See Ho2ru, Left to Solve board note 2743439, for the stream convention
with physical north edges in place of our physical south edges.
-/
namespace RotorDual
open Finset

variable {R : ℤ} {F : Edge → ℤ}

def Closed (R : ℤ) (F : Edge → ℤ) : Prop :=
  (∀ x y : ℤ, 0 ≤ y →
    F (false,x+1,y) - F (false,x,y) + F (true,x,y) - F (true,x,y+1) = 0) ∧
  (∀ x : ℤ, F (true,x,R) = 0) ∧
  ∀ x y : ℤ, x = -R ∨ x = R → F (false,x,y) = 0

def sheet (R : ℤ) (F : Edge → ℤ) (p : Pt) :=
  -(∑ i ∈ Ico p.2 R, F (false,p.1,i))

lemma vanish_sheet (h : Closed R F) : Vanish R (sheet R F) := by
  rintro ⟨x,y⟩ _ (a|a|a)
  · simp [sheet,h.2.2 x _ (.inl a)]
  · simp [sheet,h.2.2 x _ (.inr a)]
  · change y = R at a
    simp [sheet,a]

lemma up_sheet (F : Edge → ℤ) (x : ℤ) {y : ℤ} (hy : y < R) :
    sheet R F (x,y) = sheet R F (x,y+1) - F (false,x,y) := by
  have eq : Ico y R = insert y (Ico (y+1) R) := by
    ext a
    simp only [mem_insert,mem_Ico]
    omega
  simp only [sheet,eq,sum_insert (by simp : y ∉ Ico (y+1) R)]
  ring

theorem down_induction {P : ℤ → Prop} {a b : ℤ} (h : a ≤ b) (hb : P b)
    (step : ∀ i, a ≤ i → i < b → P (i+1) → P i) : P a := by
  classical
  by_contra bad
  let S := (Icc a b).filter (fun i => ¬ P i)
  have non : S.Nonempty := ⟨a,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,h⟩,bad⟩⟩
  obtain ⟨i,hi,hi'⟩ := exists_max_image S id non
  obtain ⟨u,notP⟩ := mem_filter.mp hi
  obtain ⟨l,r⟩ := mem_Icc.mp u
  have lt : i < b := lt_of_le_of_ne r (by intro eq; exact notP (eq ▸ hb))
  apply notP (step i l lt ?_)
  by_contra no
  have t : i+1 ≤ i := hi' (i+1) (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,no⟩)
  omega

lemma right_sheet (h : Closed R F) (x : ℤ) {y : ℤ} (hy : 0 ≤ y) (ht : y ≤ R) :
    sheet R F (x+1,y) - sheet R F (x,y) = F (true,x,y) := by
  refine down_induction (P := fun i => sheet R F (x+1,i) - sheet R F (x,i) =
    F (true,x,i)) ht ?_ ?_
  · simp [sheet,h.2.1]
  · intro i hi hi' ih
    rw [up_sheet _ _ hi',up_sheet _ x hi']
    have := h.1 x i (hy.trans hi)
    omega

theorem integrating (h : Closed R F) (e : Edge) (he : e ∈ edges R) :
    diff (sheet R F) e = F e := by
  rcases e with ⟨b,x,y⟩
  cases b
  · simp [edges,hedges,vedges] at he
    change sheet R F (x,y+1) - sheet R F (x,y) = F (false,x,y)
    rw [up_sheet _ _ (show y < R by omega)]
    ring
  · simp [edges,hedges,vedges] at he
    exact right_sheet h x (by omega) (by omega)

def direct : Edge := (true,-1,0)
def baseCurrent (k : ℤ) (e : Edge) : ℤ := if e = direct then k else 0

theorem direct_mem (hR : 1 ≤ R) : direct ∈ edges R := by
  simp [direct,edges,hedges,vedges]
  omega

theorem rightGround {ψ : Pt → ℤ} {m : ℤ} (hR : 1 ≤ R) (hv : Vanish R ψ)
    (b : ∀ x : ℤ, -R ≤ x → x < R → ψ (x+1,0) - ψ (x,0) =
      (if m=x+1 then (1:ℤ) else 0) - if x+1=0 then 1 else 0) (hm : m ≤ 0) :
    ψ (0,0) = 0 := by
  refine down_induction (P := fun i => ψ (i,0) = 0) (show (0:ℤ) ≤ R by omega) ?_ ?_
  · exact hv _ (by simp [faces]; omega) (Or.inr (Or.inl rfl))
  · intro i hi lt ih
    have := b i (by omega) lt
    rw [if_neg (by omega),if_neg (by omega)] at this
    omega

theorem leftGround {ψ : Pt → ℤ} {m : ℤ} (hR : 1 ≤ R) (hv : Vanish R ψ)
    (b : ∀ x : ℤ, -R ≤ x → x < R → ψ (x+1,0) - ψ (x,0) =
      (if m=x+1 then (1:ℤ) else 0) - if x+1=0 then 1 else 0) (hm : 0 ≤ m) :
    ψ (-1,0) = 0 := by
  refine down_induction (P := fun i => ψ (-i,0) = 0) hR ?_ ?_
  · exact hv _ (by simp [faces]; omega) (Or.inl rfl)
  · intro i hi lt ih
    have := b (-(i+1)) (by omega) (by omega)
    rw [if_neg (by omega),if_neg (by omega),show -(i+1)+1 = -i by omega] at this
    omega

end RotorDual
#print axioms RotorDual.integrating
#print axioms RotorDual.leftGround
#print axioms RotorDual.rightGround
