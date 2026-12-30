import Matching

/-!
A compact primitive of the zero-curl current, including the outer faces.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorDual
open Finset

def primitive (K : Edge → ℤ) (p : Pt) :=
  ∑ y ∈ Ico (0:ℤ) p.2, K (true,p.1-1,y)
def grad (u : Pt → ℤ) (e : Edge) : ℤ :=
  if e.1 then u (e.2.1+1,e.2.2+1) - u (e.2.1+1,e.2.2)
  else u (e.2.1,e.2.2+1) - u (e.2.1+1,e.2.2+1)
def pin (x y : ℤ) (p : Pt) : ℤ := if p = (x,y) then 1 else 0

def Off (R : ℤ) (K : Edge → ℤ) := ∀ e, e ∉ edges R → K e = 0
def ClosedCurl (R : ℤ) (K : Edge → ℤ) :=
  ∀ ψ : Pt → ℤ, ∑ e ∈ edges R, K e * diff ψ e = 0

variable {R : ℤ} {K : Edge → ℤ}

theorem local_eq (off : Off R K) (h : ClosedCurl R K) (x y : ℤ) :
    K (true,x-1,y) + K (false,x,y-1) - K (true,x,y) - K (false,x,y) = 0 := by
  let f (a : Edge) (e : Edge) := if e=a then K a else 0
  have sing (a : Edge) : ∑ e ∈ edges R, f a e = K a := by
    by_cases m : a ∈ edges R
    · simp [f,m]
    · simp [f,off _ m]
  have atom (a e : Edge) : f a e = if e=a then K e else 0 := by
    by_cases t : e=a <;> simp [f,t]
  have eq (e : Edge) : K e * diff (pin x y) e =
      f (true,x-1,y) e + f (false,x,y-1) e - f (true,x,y) e - f (false,x,y) e := by
    simp only [atom]
    rcases e with ⟨b,i,j⟩
    have a : i+1=x ↔ i=x-1 := by omega
    have c : j+1=y ↔ j=y-1 := by omega
    cases b <;> simp [diff,pin,edgeTip,a,c,mul_sub,mul_ite]
  have u := h (pin x y)
  simp only [eq,sum_add_distrib,sum_sub_distrib,sing] at u
  exact u

lemma primitive_incr (K : Edge → ℤ) (x y : ℤ) (h : 0 ≤ y) :
    primitive K (x,y+1) = primitive K (x,y) + K (true,x-1,y) := by
  have ins : Ico 0 (y+1) = insert y (Ico 0 y) := by
    ext a; simp only [mem_insert,mem_Ico]; omega
  simp only [primitive,ins,sum_insert (by simp : y ∉ Ico 0 y)]
  rw [add_comm]

lemma primitive_low (K : Edge → ℤ) (x y : ℤ) (h : y ≤ 0) :
    primitive K (x,y) = 0 := by simp [primitive,Ico_eq_empty_of_le h]

lemma primitive_row (off : Off R K) (h : ClosedCurl R K) (x y : ℤ) (hy : 0 ≤ y) :
    primitive K (x,y) - primitive K (x+1,y) = K (false,x,y-1) := by
  obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le hy
  induction k with
  | zero =>
    have e : K (false,x,-1) = 0 := off _ (by simp [edges,hedges,vedges])
    simp [primitive,e]
  | succ k ih =>
    rw [Nat.cast_succ,primitive_incr _ _ _ (by omega),primitive_incr _ _ _ (by omega),
      add_sub_cancel_right,add_sub_cancel_right]
    have := local_eq off h x k
    omega

theorem primitive_grad (off : Off R K) (h : ClosedCurl R K) (e : Edge) :
    grad (primitive K) e = K e := by
  rcases e with ⟨b,x,y⟩
  by_cases hy : 0 ≤ y
  · cases b
    · simpa [grad] using primitive_row off h x (y+1) (by omega)
    · simp [grad,primitive_incr _ _ _ hy]
  · have z := off (b,x,y) (by cases b <;> simp [edges,hedges,vedges,hy])
    simp [grad,primitive_low _ _ y (by omega),primitive_low _ _ (y+1) (by omega),z]

lemma side_zero (off : Off R K) (x y : ℤ) (hx : x < 1-R ∨ R < x) :
    primitive K (x,y) = 0 := by
  apply sum_eq_zero
  intro i _
  apply off
  simp [edges,hedges,vedges]
  omega

theorem primitive_off (off : Off R K) (h : ClosedCurl R K) (p : Pt) (hp : p ∉ verts R) :
    primitive K p = 0 := by
  rcases p with ⟨x,y⟩
  by_cases hx : x < 1-R ∨ R < x
  · exact side_zero off x y hx
  by_cases hy : y ≤ 0
  · exact primitive_low _ x y hy
  have high : R < y := by simp [verts] at hp; omega
  refine down_induction (P := fun i => primitive K (i,y) = 0) (show x ≤ R+1 by omega)
    (side_zero off _ _ (by omega)) ?_
  intro i _ _ ih
  have z := off (false,i,y-1) (by simp [edges,hedges,vedges]; omega)
  have t := primitive_row off h i y (by omega)
  omega

def InBox (R : ℤ) (u : Pt → ℤ) := ∀ p, p ∉ verts R → u p = 0
def Calibrates (K : Edge → ℤ) (u : Pt → ℤ) :=
  ∀ e, K e = grad u e ∨ K e = grad u e + 1

/-- A compact exact binary calibration, all edges at once, including the
unvisited part of the original half-plane. -/
theorem calibration {n : ℕ} (b : Fits R n) :
    ∃ u : Pt → ℤ, InBox R u ∧ Calibrates (flow n) u := by
  obtain ⟨t,ht,he⟩ := representative n R (le_trans (by decide) b.1) (fits_support b)
  let K (e : Edge) := if e ∈ edges R then flow n e - t e else 0
  have off : Off R K := fun _ h => if_neg h
  have curl : ClosedCurl R K := by
    intro ψ
    rw [← he ψ]
    refine sum_congr rfl (fun e he => ?_)
    rw [show K e = flow n e - t e from if_pos he]
  refine ⟨primitive K,primitive_off off curl,fun e => ?_⟩
  rw [primitive_grad off curl]
  by_cases m : e ∈ edges R
  · have a := ht e
    simp only [K,if_pos m]
    omega
  · have z : flow n e = 0 := outside (fits_support b) m
    exact Or.inl (z.trans (off e m).symm)

end RotorDual
end
#print axioms RotorDual.local_eq
#print axioms RotorDual.primitive_grad
#print axioms RotorDual.calibration
