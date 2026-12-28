import Mathlib.Tactic

/- Local parts of the two-index construction. f is the index of the
   clique colour, g the index of the other colour. The actual triples
   considered in the rules have distinct vertices. -/
namespace TwoIndex
variable {X I : Type*} (f g : X → I)

def Same (h : X → I) (x y z : X) : Prop := h x = h y ∧ h x = h z
def Lose (x y z : X) : Prop := Same g x y z ∧ ¬ Same f x y z

/-- Either the first doubled position loses the tournament test,
    or the second doubled position does. -/
def Guard (a a' b b' : X) : Prop :=
  (Lose f g a a' b ∧ Lose f g a a' b') ∨
  (Lose f g b b' a ∧ Lose f g b b' a')

theorem pair (a a' b b' : X) (h : Guard f g a a' b b') :
    g a = g b ∧ g a' = g b ∧ g a = g b' := by
  simp only [Guard, Lose, Same] at h
  grind

/-- Three doubled positions cannot be part of a clique.
    Only three of the eight transversal tests are needed. -/
theorem three (a a' b b' c c' : X)
    (hab : Guard f g a a' b b') (hac : Guard f g a a' c c')
    (t₁ : Same g a b c → Same f a b c)
    (t₂ : Same g a' b c → Same f a' b c)
    (t₃ : Same g a b' c → Same f a b' c) : False := by
  obtain ⟨h₁, h₂, h₃⟩ := pair f g _ _ _ _ hab
  have h₄ := (pair f g _ _ _ _ hac).1
  have e₁ := t₁ ⟨h₁,h₄⟩
  have e₂ := t₂ ⟨h₂,h₂.trans (h₁.symm.trans h₄)⟩
  have e₃ := t₃ ⟨h₃,h₄⟩
  simp only [Same] at e₁ e₂ e₃
  rcases hab with h | h
  · exact h.1.2 ⟨e₁.1.trans e₂.1.symm,e₁.1⟩
  · exact h.1.2 ⟨e₁.1.symm.trans e₃.1,e₁.1.symm⟩

/-- Having two points on the designated side forces a single index
    throughout a mixed clique. -/
theorem monochrome (U V : Set X) (a b z : X)
    (ha : a ∈ U) (hb : b ∈ U) (hz : z ∈ V) (hne : a ≠ b)
    (rule : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∀ w ∈ V, Same f x y w) :
    ∀ x ∈ U ∪ V, f x = f a := by
  intro x hx
  rcases hx with h | h
  · by_cases he : a = x
    · rw [he]
    · exact (rule a ha x h he z hz).1.symm
  · exact (rule a ha b hb hne x h).2.symm

theorem cap (q u side used : ℕ) (hu : u = q/8)
    (hs : side ≤ (q+1)/2) (bound : used ≤ side + 2*(u-2)) (hq : 32 ≤ q) :
    4*used+4 ≤ 3*q := by omega

theorem repeats (q used dup : ℕ) (h : 4*used+4 ≤ 3*q)
    (k : q ≤ used + dup + 1) : q ≤ 4*dup := by omega

theorem conditional (p b y η : ℝ) (hp : 0 < p) (hb : 0 ≤ b)
    (hy : 0 ≤ y) (hη : 0 ≤ η) (hb' : b ≤ η*p) (hy' : y ≤ η*p) :
    1-η ≤ (p+y)/(p+b) ∧ (p+y)/(p+b) ≤ 1+η := by
  have hpos : 0 < p+b := by linarith
  rw [le_div_iff₀ hpos, div_le_iff₀ hpos]
  constructor <;> nlinarith [mul_nonneg hη hb]

theorem mass (n : ℝ) (hn : 0 < n) (a b c : ℝ)
    (x : a ≥ n/100) (y : b ≥ n/100) (z : c ≥ n/100) :
    a*b*c/8/(2*n)^3 > 1/100000000 := by
  have ha : 0 ≤ n/100 := by positivity
  have ht := mul_le_mul (mul_le_mul x y ha (ha.trans x)) z ha
    (mul_nonneg (ha.trans x) (ha.trans y))
  have h3 : 0 < n^3 := by positivity
  rw [gt_iff_lt, lt_div_iff₀ (by positivity : 0 < (2*n)^3)]
  linarith

#print axioms pair
#print axioms three
#print axioms monochrome
#print axioms cap
#print axioms repeats
#print axioms conditional
#print axioms mass
end TwoIndex
