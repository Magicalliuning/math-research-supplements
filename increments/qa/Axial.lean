import Examples

noncomputable section
namespace Paired.High
open Finset Module Submodule
open scoped RealInnerProductSpace Classical
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
abbrev Sites (I : Type) := I ⊕ Bool
def flipBool : Equiv.Perm Bool := ⟨(!·),(!·),by intro b; cases b <;> rfl,by intro b; cases b <;> rfl⟩
def swap (I : Type) : Equiv.Perm (Sites I) := Equiv.sumCongr (Equiv.refl I) flipBool
def points (u : I → E) (v : E) : Sites I → E := Sum.elim u (fun b => if b then (2:ℝ) • v else v)
def shift (I : Type) : Sites I → ℝ := Sum.elim (fun _ => 0) (fun b => if b then -3 else 3)
def rad (I : Type) [Fintype I] := 5/2 - 9 / sz (Sites I)
structure BaseData (u : I → E) (v : E) : Prop where
  inj : Function.Injective u
  sum : ∑ i, u i = 0
  unit : ‖v‖ = 1
  ort : ∀ i, ⟪u i,v⟫ = 0
  norm : ∀ i, ‖u i‖ ^ 2 = rad I

variable {u : I → E} {v : E}
theorem points_inj (a : BaseData u v) : Function.Injective (points u v) := by
  have q : ⟪v,v⟫ = 1 := by rw [real_inner_self_eq_norm_sq,a.unit,one_pow]
  have f (i) (b : Bool) : u i ≠ (if b then (2:ℝ) • v else v) := by
    intro eq
    have t := a.ort i
    rw [eq] at t
    cases b <;> norm_num [real_inner_smul_left,q] at t <;> simp [t] at q
  have h : (2:ℝ) • v ≠ v := by
    intro eq
    have t := congrArg (fun w => ⟪w,v⟫) eq
    simp only [real_inner_smul_left,q] at t
    norm_num at t
  rintro (i|b) (j|c) eq
  · exact congrArg Sum.inl (a.inj eq)
  · exact (f i c eq).elim
  · exact (f j b eq.symm).elim
  · cases b <;> cases c <;> first | rfl | exact (h eq).elim | exact (h eq.symm).elim

theorem cross (a : BaseData u v) (i : I) (r : ℝ) :
    ‖u i - r • v‖^2 = rad I + r^2 := by
  rw [norm_sub_sq_real,inner_smul_right,a.ort,a.norm,norm_smul,a.unit,Real.norm_eq_abs,
    mul_one,sq_abs];ring

theorem changeEdges (a : BaseData u v) (i j : Sites I) (ne : i ≠ j) :
    dist2 (points u v) (swap I i) (swap I j) - dist2 (points u v) i j =
      shift I i + shift I j := by
  have b (k : I) : ‖u k - v‖^2 = rad I + 1 := by simpa using cross a k 1
  have c (k : I) : ‖v - u k‖^2 = rad I + 1 := by rw [norm_sub_rev,b]
  have d (k : I) : ‖(2:ℝ) • v - u k‖^2 = rad I + 2^2 := by rw [norm_sub_rev,cross a]
  rcases i with i|(_|_) <;> rcases j with j|(_|_) <;>
    first | exact (ne rfl).elim |
      (simp [dist2,points,swap,flipBool,shift,b,c,d,cross a] <;>
        try rw [norm_sub_rev])
  all_goals ring

theorem total (a : BaseData u v) : ∑ i, points u v i = (3:ℝ) • v := by
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  change (∑ i, u i) + ((2:ℝ) • v + v) = _
  rw [a.sum,zero_add,show (3:ℝ) = 2+1 by norm_num, add_smul,one_smul]

def midRow (u : I → E) (v : E) :=
  sz (Sites I) * rad I + ∑ i, ‖points u v i‖^2

theorem raw_row {J : Type} [Fintype J] (x : J → E) (i : J) :
    row (dist2 x) i = sz J * ‖x i‖^2 - 2 * ⟪x i, ∑ j, x j⟫ + ∑ j, ‖x j‖^2 := by
  simp only [row,dist2,norm_sub_sq_real,sum_add_distrib,sum_sub_distrib,sum_const,
    card_univ,nsmul_eq_mul,← sz_def,← mul_sum,← inner_sum]

theorem rows (a : BaseData u v) (n : 4 ≤ Fintype.card (Sites I)) (i : Sites I) :
    row (dist2 (points u v)) i =
      midRow u v - (sz (Sites I) - 2) * shift I i / 2 := by
  have q : sz (Sites I) ≠ 0 := by linarith [size n]
  have h : sz (Sites I) * rad I = sz (Sites I) * (5/2) - 9 := by
    rw [rad,mul_sub,mul_div_cancel₀ _ q]
  rw [raw_row,total a,inner_smul_right,midRow]
  rcases i with i|(_|_)
  · change sz (Sites I) * ‖u i‖^2 - 2 * (3 * ⟪u i,v⟫) + _ =
      _ - (sz (Sites I) - 2) * 0 / 2
    rw [a.norm,a.ort];ring
  · simp only [points,Sum.elim_inr,Bool.false_eq_true,if_false,shift,
      real_inner_self_eq_norm_sq,a.unit]
    linear_combination -h
  · simp only [points,Sum.elim_inr,if_true,shift,real_inner_smul_left,norm_smul,
      real_inner_self_eq_norm_sq,a.unit,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linear_combination -h

omit [Fintype I] in
theorem shifts (i : Sites I) : shift I (swap I i) = -shift I i := by
  rcases i with i|(_|_) <;> simp [swap,flipBool,shift]

theorem bothRows (a : BaseData u v) (n : 4 ≤ Fintype.card (Sites I)) (i : Sites I) :
    row (dist2 (points u v)) (swap I i) + row (dist2 (points u v)) i = 2 * midRow u v := by
  rw [rows a n,rows a n,shifts];ring

theorem mid_iff (a : BaseData u v) (n : 4 ≤ Fintype.card (Sites I)) (i : Sites I) :
    middle (points u v) i ↔ shift I i = 0 := by
  have s := rowFlip n _ (bothRows a n) i
  have r := row_eff n (dist2 (points u v)) (swap I i)
  have q := row_eff n (dist2 (points u v)) i
  rw [rows a n,shifts,s] at r
  rw [rows a n] at q
  have t : (sz (Sites I)-2) * (eff (dist2 (points u v)) i + shift I i / 2) = 0 := by
    linear_combination (r-q)/2
  have b := (mul_eq_zero.mp t).resolve_left (by linarith [size n])
  rw [middle_iff n];constructor <;> intro p <;> linarith

theorem count (a : BaseData u v) (n : 4 ≤ Fintype.card (Sites I)) :
    numMid (points u v) = Fintype.card I := by
  let f : I → {i // middle (points u v) i} :=
    fun i => ⟨.inl i,(mid_iff a n _).mpr rfl⟩
  apply Eq.symm
  apply Fintype.card_congr (Equiv.ofBijective f _)
  constructor
  · exact fun _ _ q => Sum.inl.inj (congrArg Subtype.val q)
  · rintro ⟨i,h⟩
    rw [mid_iff a n] at h
    rcases i with i|(_|_)
    · exact ⟨i,rfl⟩
    all_goals norm_num [shift] at h
end Paired.High
