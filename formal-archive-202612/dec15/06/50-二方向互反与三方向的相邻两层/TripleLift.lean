import Mathlib

/-! Two staggered triples and the true half-turn identities. -/
namespace A402459.TripleLift

theorem reciprocal (c b s : ℚ) (hs : s^2=1) (hb : b^2-c^2=1/2) :
    (b+s*c)*(b-s*c)=1/2 := by
  calc
    _ = b^2-s^2*c^2 := by ring
    _ = _ := by rw [hs,one_mul,hb]

theorem mass (x y A B u v D L : ℝ)
    (hp : 0<x) (hq : 0<y)
    (hx : x ≤ 4*L*A) (hy : y ≤ 4*L*B) (hD : D ≤ 2*x*y)
    (hu : 0<u) (hv : 0<v) (h₁ : u*y ≤ x) (h₂ : v*x ≤ y) :
    u*D ≤ 32*L^2*A^2 ∧ v*D ≤ 32*L^2*B^2 := by
  constructor
  · calc
      _ ≤ u*(2*x*y) := mul_le_mul_of_nonneg_left hD hu.le
      _ = 2*x*(u*y) := by ring
      _ ≤ 2*x*x := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = 2*x^2 := by ring
      _ ≤ 2*(4*L*A)^2 := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ v*(2*x*y) := mul_le_mul_of_nonneg_left hD hv.le
      _ = 2*y*(v*x) := by ring
      _ ≤ 2*y*y := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = 2*y^2 := by ring
      _ ≤ 2*(4*L*B)^2 := by gcongr
      _ = _ := by ring

def Triple (x y : ℝ) : Prop :=
    -1/2≤x ∧ x≤1/2 ∧ -1/2≤y ∧ y≤1/2 ∧ -1/2≤x+y ∧ x+y≤1/2

theorem equal_or_endpoint (x y : ℝ) (n : ℤ) (he : y-x=n) (hs : Triple x y) :
    (x=y ∧ -1/4≤x ∧ x≤1/4) ∨ x=1/2 ∨ x= -1/2 := by
  unfold Triple at hs
  have h₁ : (-1:ℤ) ≤ n := by exact_mod_cast (show (-1:ℝ) ≤ n by linarith)
  have h₂ : n ≤ (1:ℤ) := by exact_mod_cast (show (n:ℝ) ≤ 1 by linarith)
  rcases (show n=0 ∨ n= -1 ∨ n=1 by omega) with hn|hn|hn
  · rw [hn,Int.cast_zero] at he
    exact Or.inl ⟨by linarith,by linarith,by linarith⟩
  · rw [hn,Int.cast_neg,Int.cast_one] at he
    exact Or.inr (Or.inl (by linarith))
  · rw [hn,Int.cast_one] at he
    exact Or.inr (Or.inr (by linarith))

theorem tail_lift (a b c d : ℝ) (i j k : ℤ) (hu : Triple a b) (hv : Triple c d)
    (h₁ : b-a=i) (h₂ : d-c=j) (h₃ : c-a=1/10+k) :
    a=b ∧ c=d ∧ c-a=1/10 := by
  have hk₁ : (-2:ℤ)<k := by exact_mod_cast (show (-2:ℝ)<k by unfold Triple at *; linarith)
  have hk₂ : k<(1:ℤ) := by exact_mod_cast (show (k:ℝ)<1 by unfold Triple at *; linarith)
  have ha := equal_or_endpoint _ _ _ h₁ hu
  have hc := equal_or_endpoint _ _ _ h₂ hv
  rcases (show k=0 ∨ k= -1 by omega) with hk|hk
  · rw [hk,Int.cast_zero] at h₃
    rcases ha with ha|ha|ha <;> rcases hc with hc|hc|hc
    · exact ⟨ha.1,hc.1,by linarith⟩
    all_goals linarith
  · rw [hk,Int.cast_neg,Int.cast_one] at h₃
    rcases ha with ha|ha|ha <;> rcases hc with hc|hc|hc <;> linarith

theorem ternary_line (a b c : ℤ) (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1)
    (hc : 0≤c ∧ c≤1) (h : (a-2*b+c)%3=0) : a=b ∧ b=c := by
  have h' : a-2*b+c=0 := by omega
  rcases (show b=0 ∨ b=1 by omega) with hb'|hb' <;> omega

theorem digit_obstruction (a b c d e f : ℤ) (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1)
    (hc : 0≤c ∧ c≤1) (hd : 0≤d ∧ d≤1) (he : 0≤e ∧ e≤1) (hf : 0≤f ∧ f≤1)
    (h : (a-2*b+c)%3=0) (h' : (d-2*e+f)%3=0) (hn : ((e-d)-(b-a))%3=1) :
    False := by
  have h₁ := ternary_line _ _ _ ha hb hc h
  have h₂ := ternary_line _ _ _ hd he hf h'
  omega

theorem expansion (u v w X : ℤ) :
    (X^3-1)*((u+v*X)*(X^3-1)+w*(X-1))=
      v*X^7+u*X^6+(-2*v+w)*X^4+(-2*u-w)*X^3+(v-w)*X+u+w := by ring

theorem no_ninth (u v w a b : ℤ)
    (h₁ : v=b) (h₂ : u=a) (h₃ : -2*v+w=b) (h₄ : -2*u-w=a)
    (h₅ : v-w=b) : u=0 ∧ v=0 ∧ w=0 := by omega

theorem valuation (t e : ℕ) (ht : t≤e) : 2*t-e=t-min t (e-t) := by omega

theorem full_or_previous (n k : ℕ) (hn : 2≤n) (hk : k≤n) :
    k=n ∨ k=n-1 ∨ k≤n-2 := by omega

#print axioms reciprocal
#print axioms mass
#print axioms equal_or_endpoint
#print axioms tail_lift
#print axioms ternary_line
#print axioms digit_obstruction
#print axioms expansion
#print axioms no_ninth
#print axioms valuation
#print axioms full_or_previous
end A402459.TripleLift
