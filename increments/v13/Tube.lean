import ThroughAudit
import Pivot
open V13.Gram
noncomputable section
namespace V13.Tube

def size (X : Fin 3 → E) := Real.sqrt (∑ i, ‖X i‖^2)

theorem sizeSq (X : Fin 3 → E) : (size X)^2 = ∑ i, ‖X i‖^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem sizeNN (X : Fin 3 → E) : 0 ≤ size X := Real.sqrt_nonneg _

def short (a : Row 3) (n : ℕ) : Prop := ∑ i, (a i)^2 ≤ (n:ℤ)^2
instance (a : Row 3) (n : ℕ) : Decidable (short a n) := by unfold short;infer_instance

theorem bound (X : Fin 3 → E) {a : Row 3} {n : ℕ} (q : short a n) :
    ‖lin X a‖ ≤ n*size X := by
  have h := norm_sum_le Finset.univ (fun i => (a i:ℝ) • X i)
  simp only [norm_smul,Real.norm_eq_abs] at h
  have v := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |(a i:ℝ)|) (fun i => ‖X i‖)
  simp only [sq_abs] at v
  have k : (∑ i, (a i:ℝ)^2) ≤ (n:ℝ)^2 := by unfold short at q;exact_mod_cast q
  apply le_of_sq_le_sq _ (mul_nonneg (Nat.cast_nonneg _) (sizeNN _))
  rw [mul_pow,sizeSq]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (v.trans (mul_le_mul_of_nonneg_right k (Finset.sum_nonneg fun _ _ => sq_nonneg _)))

theorem error {a b x y : E} {F h C D : ℝ}
    (hf : 0 ≤ F) (hh : 0 ≤ h) (ca : ‖a‖ ≤ C*F) (db : ‖a-b‖ ≤ D*F)
    (xa : ‖x-a‖ ≤ h*F) (yb : ‖y-b‖ ≤ h*F) (ok : inner ℝ x (x-y) ≤ 0) :
    inner ℝ a (a-b) ≤ (h*D+(C+h)*(2*h))*F^2 := by
  let z := (x-a)-(y-b)
  have zn : ‖z‖ ≤ h*F+h*F := (norm_sub_le _ _).trans (add_le_add xa yb)
  have xn : ‖x‖ ≤ C*F+h*F := by
    have q := (norm_add_le a (x-a)).trans (add_le_add ca xa)
    rwa [show a+(x-a)=x by abel] at q
  have first := (abs_real_inner_le_norm (x-a) (a-b)).trans
    (mul_le_mul xa db (norm_nonneg _) (mul_nonneg hh hf))
  have second := (abs_real_inner_le_norm x z).trans
    (mul_le_mul xn zn (norm_nonneg _) ((norm_nonneg _).trans xn))
  have eq : inner ℝ x (x-y) =
      inner ℝ a (a-b)+inner ℝ (x-a) (a-b)+inner ℝ x z := by
    rw [← inner_add_left,show a+(x-a)=x by abel,← inner_add_right,
      show a-b+z=x-y by unfold z;abel]
  linarith only [(abs_le.mp first).1,(abs_le.mp second).1,eq,ok]

abbrev Labels := Fin 13
abbrev Data := Labels → Row 3
abbrev Arc := Labels × Labels × ℕ

def penalty (h : ℕ) : ℤ := h*111000+(80000+(h:ℤ))*(2*h)

def unitMat : Mat 3 := fun i j => if i=j then 1 else 0
theorem diagEnergy (X : Fin 3 → E) : form X unitMat = (size X)^2 := by
  rw [sizeSq]
  simp [form,unitMat,ite_mul]

def test (P : Data) (h : ℕ) (e : Arc) : Mat 3 :=
  minus (prod (P e.1,P e.1-P e.2.1)) (scale (2*penalty h) unitMat)

def matrix (P : Data) (h : ℕ) : List Arc → Mat 3
  | [] => fun _ _ => 0
  | e::l => plus (scale e.2.2 (test P h e)) (matrix P h l)

def fits (v : Labels → E) (P : Data) (X : Fin 3 → E) (h : ℕ) :=
  ∀ i, ‖Orbit.spoke v i-lin X (P i)‖ ≤ h*size X

def small (P : Data) (e : Arc) :=
  short (P e.1) 80000 ∧ short (P e.1-P e.2.1) 111000
instance (P : Data) (e : Arc) : Decidable (small P e) := by unfold small;infer_instance

variable {v : Labels → E} {P : Data} {X : Fin 3 → E} {h : ℕ}

theorem step (near : fits v P X h) (e : Arc) (limits : small P e)
    (ok : blocked (centroid (hull v)) (v e.1) (v e.2.1)) :
    form X (test P h e) ≤ 0 := by
  have d := bound X limits.2
  rw [lin_sub] at d
  have q : inner ℝ (Orbit.spoke v e.1) (Orbit.spoke v e.1-Orbit.spoke v e.2.1) ≤ 0 := by
    rw [Orbit.spoke,Orbit.spoke,sub_sub_sub_cancel_right,
      show v e.1-v e.2.1 = -(v e.2.1-v e.1) by abel,inner_neg_right]
    exact neg_nonpos.mpr ok
  have m := error (sizeNN X) (Nat.cast_nonneg h) (bound X limits.1) d (near _) (near _) q
  rw [test,subForm,value,scaleForm,diagEnergy]
  simp only [lin_sub,penalty,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,
    Nat.cast_ofNat] at m ⊢
  linarith only [m]

theorem impossible (near : fits v P X h) (nz : ∃ i, X i ≠ 0) (l : List Arc)
    (limits : ∀ e ∈ l, small P e) (valid : validMatrix (matrix P h l) = true)
    (ok : ∀ e ∈ l, blocked (centroid (hull v)) (v e.1) (v e.2.1)) : False := by
  rw [validMatrix,Bool.and_eq_true,decide_eq_true_eq] at valid
  apply (pivotPositive _ valid.1 valid.2 X nz).not_ge
  clear valid
  induction l with
  | nil => simp [matrix,form]
  | cons e l ih =>
    rw [List.forall_mem_cons] at limits ok
    rw [matrix,addForm,scaleForm]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (step near e limits.1 ok.1)) (ih limits.2 ok.2)

end V13.Tube
