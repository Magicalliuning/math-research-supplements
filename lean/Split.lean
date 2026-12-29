import Geometry
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Edge
open Wave.Witness Wave.Mom
noncomputable section

def mid (a b : Shape) := (1/2:ℝ) • (a+b)
theorem split_tri {a b c x : Shape} (h : InTri a b c x) :
    InTri a (mid a b) (mid a c) x ∨
    InTri (mid a b) b (mid b c) x ∨
    InTri (mid a c) (mid b c) c x ∨
    InTri (mid a b) (mid b c) (mid a c) x := by
  obtain ⟨r,s,t,hr,hs,ht,rfl⟩ := h
  by_cases ha : s+t ≤ r
  · left
    refine ⟨r-(s+t),2*s,2*t,sub_nonneg.mpr ha,by positivity,by positivity,?_⟩
    unfold mid
    module
  right
  by_cases hb : r+t ≤ s
  · left
    refine ⟨2*r,s-(r+t),2*t,by positivity,sub_nonneg.mpr hb,by positivity,?_⟩
    unfold mid
    module
  right
  by_cases hc : r+s ≤ t
  · left
    refine ⟨2*r,2*s,t-(r+s),by positivity,by positivity,sub_nonneg.mpr hc,?_⟩
    unfold mid
    module
  right
  refine ⟨r+s-t,s+t-r,r+t-s,by linarith,by linarith,by linarith,?_⟩
  unfold mid
  module

def halfway (a b : Z3) : Z3 :=
  ![(a 0+b 0)/2,(a 1+b 1)/2,(a 2+b 2)/2]
def exactHalf (a b : Z3) : Bool :=
  decide (a 0+b 0=2*halfway a b 0 ∧ a 1+b 1=2*halfway a b 1 ∧ a 2+b 2=2*halfway a b 2)
theorem half_exact {a b : Z3} (h : exactHalf a b) :
    lift3 (halfway a b) = mid (lift3 a) (lift3 b) := by
  have he : ∀ i, a i+b i=2*halfway a b i := by
    rw [exactHalf,decide_eq_true_eq] at h
    intro i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  funext i
  have hc : (a i:ℝ)+(b i:ℝ)=2*(halfway a b i:ℝ) := by exact_mod_cast he i
  simp only [mid,Pi.smul_apply,Pi.add_apply,smul_eq_mul,lift3]
  linarith only [hc]

abbrev Leaf := Z3 → Z3 → Z3 → Bool
def fill (f : Leaf) : ℕ → Leaf
  | 0 => f
  | d+1 => fun a b c => f a b c ||
      (exactHalf a b && exactHalf b c && exactHalf a c &&
        let p := halfway a b
        let q := halfway b c
        let r := halfway a c
        fill f d a p r && fill f d p b q && fill f d r q c && fill f d p q r)

theorem fill_ok {P : Shape → Prop} {f : Leaf}
    (hf : ∀ a b c, f a b c → ∀ x, InTri (lift3 a) (lift3 b) (lift3 c) x → P x)
    (d : ℕ) {a b c : Z3} (h : fill f d a b c) (x : Shape)
    (hx : InTri (lift3 a) (lift3 b) (lift3 c) x) : P x := by
  induction d generalizing a b c with
  | zero => exact hf a b c h x hx
  | succ d ih =>
    simp only [fill,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h|⟨⟨⟨hab,hbc⟩,hac⟩,⟨⟨h1,h2⟩,h3⟩,h4⟩
    · exact hf a b c h x hx
    have e := split_tri hx
    rw [← half_exact hab,← half_exact hbc,← half_exact hac] at e
    rcases e with ha|hb|hc|hd
    · exact ih h1 ha
    · exact ih h2 hb
    · exact ih h3 hc
    · exact ih h4 hd

end
end Wave.Edge

#print axioms Wave.Edge.fill_ok
