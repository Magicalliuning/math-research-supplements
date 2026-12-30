import Mathlib.Tactic

/- Algebraic tests and quantitative steps for the affine construction. -/
namespace AffineProjection
section FieldPart
variable {F : Type*} [Field F]

def line (a b x : F) := a*x+b

theorem unique (a b c d x y : F) (h : x ≠ y)
    (hx : line a b x = line c d x) (hy : line a b y = line c d y) :
    a = c ∧ b = d := by
  unfold line at hx hy
  have e : (a-c)*(x-y) = 0 := by linear_combination hx - hy
  have ha := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr h))
  subst c
  exact ⟨rfl, add_left_cancel hx⟩

theorem interpolate (x y s t : F) (h : x ≠ y) :
    ∃ a b, line a b x = s ∧ line a b y = t := by
  let a := (s-t)/(x-y)
  have ha : a*(x-y) = s-t := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  refine ⟨a,s-a*x,?_,?_⟩
  · unfold line
    ring
  · unfold line
    linear_combination -ha

variable {I : Type*} (p v : I → F)
def fit (i j k : I) : Prop :=
  ∃ a b, line a b (p i) = v i ∧ line a b (p j) = v j ∧ line a b (p k) = v k

theorem extend (i j k : I) (a b : F) (h : p i ≠ p j)
    (hi : line a b (p i) = v i) (hj : line a b (p j) = v j)
    (hf : fit p v i j k) : line a b (p k) = v k := by
  obtain ⟨c,d,hc,hd,he⟩ := hf
  obtain ⟨rfl,rfl⟩ := unique a b c d _ _ h (hi.trans hc.symm) (hj.trans hd.symm)
  exact he

/-- A transversal with every XXY collinear has a common line. -/
theorem globalLine (U V : Set I) (i j k : I) (hi : i ∈ U) (hj : j ∈ U) (hk : k ∈ V)
    (hij : p i ≠ p j) (hik : p i ≠ p k)
    (rule : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∀ z ∈ V, fit p v x y z) :
    ∃ a b, ∀ x ∈ U ∪ V, line a b (p x) = v x := by
  obtain ⟨a,b,ha,hb⟩ := interpolate _ _ (v i) (v j) hij
  have hV : ∀ z ∈ V, line a b (p z) = v z := by
    intro z hz
    exact extend p v i j z a b hij ha hb (rule i hi j hj (fun e => hij (congrArg p e)) z hz)
  refine ⟨a,b,?_⟩
  intro x hx
  rcases hx with h | h
  · by_cases e : i = x
    · exact e ▸ ha
    · obtain ⟨c,d,u,w,t⟩ := rule i hi x h e k hk
      exact extend p v i k x a b hik ha (hV k hk) ⟨c,d,u,t,w⟩
  · exact hV x h
end FieldPart

/-- The two ways of doubling a pair of positions have opposite colours. -/
theorem double (c b : Bool) (h : b = c) (k : (!b) = c) : False := by
  cases b <;> cases c <;> simp_all

theorem deficit (q s u n : ℕ) (hq : 32 ≤ q) (hu : u = q/8)
    (hs : q/2 ≤ s) (bound : n ≤ s/2 + (u-1)) :
    8*n+q ≤ 8*s := by omega

theorem repeats (q n m w : ℕ) (h : 8*n+q ≤ 8*w)
    (k : q ≤ n + (q-w) + m) (hw : w ≤ q) :
    q ≤ 8*m := by omega

theorem conditional (p x y t : ℝ) (hp : 0 < p)
    (ht : 0 ≤ t) (h : t ≤ 1/2)
    (hx : (1-t)*p ≤ x) (hx' : x ≤ (1+t)*p)
    (hy : (1-t)*p ≤ y) (hy' : y ≤ (1+t)*p) :
    1-4*t ≤ x/y ∧ x/y ≤ 1+4*t := by
  have hpos : 0 < y := by nlinarith
  have hl : p/2 ≤ y := by nlinarith
  rw [le_div_iff₀ hpos, div_le_iff₀ hpos]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hl ht]

theorem mass (n : ℝ) (hn : 0 < n) (a b c : ℝ)
    (x : a ≥ n/100) (y : b ≥ n/100) (z : c ≥ n/100) :
    a*b*c/8/(2*n)^3 > 1/100000000 := by
  have ha : 0 ≤ n/100 := by positivity
  have ht := mul_le_mul (mul_le_mul x y ha (ha.trans x)) z ha
    (mul_nonneg (ha.trans x) (ha.trans y))
  have h3 : 0 < n^3 := by positivity
  rw [gt_iff_lt, lt_div_iff₀ (by positivity : 0 < (2*n)^3)]
  linarith

#print axioms unique
#print axioms interpolate
#print axioms extend
#print axioms globalLine
#print axioms double
#print axioms deficit
#print axioms repeats
#print axioms conditional
#print axioms mass
end AffineProjection
