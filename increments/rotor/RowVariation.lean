import DipoleProfile

/-!
Variation on a horizontal row of the two components of the dipole.
The signs at x and -x are coupled before taking absolute values.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorMode
open Finset
open RotorLog (dipoleH)

def aRow (y : ℝ) (t : ℕ) := dipoleH y t
def bRow (y : ℝ) (t : ℕ) := dipoleH t y
def jumpA (y : ℝ) (t : ℕ) := aRow y t - aRow y (t+1)
def jumpB (y : ℝ) (t : ℕ) := bRow y t - bRow y (t+1)

lemma a_nonneg (y : ℝ) (t : ℕ) : 0 ≤ aRow y t := by
  unfold aRow dipoleH
  positivity

lemma b_nonneg {y : ℝ} (h : 0 ≤ y) (t : ℕ) : 0 ≤ bRow y t := by
  unfold bRow dipoleH
  positivity

lemma a_zero (y : ℝ) : aRow y 0 = 0 := by simp [aRow,dipoleH]
lemma b_zero {y : ℝ} (h : 0 < y) : bRow y 0 = (1/Real.pi)/y := by
  simp only [bRow,dipoleH,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
  field_simp

lemma a_peak (y : ℕ) (h : 1 ≤ y) :
    2*aRow y y = (1/Real.pi)/(y:ℝ) := by
  have p : 0 < (y:ℝ) := by exact_mod_cast (show 0 < y by omega)
  unfold aRow dipoleH
  field_simp
  ring

lemma b_mono {y : ℝ} (p : 0 < y) (t : ℕ) : 0 ≤ jumpB y t := by
  unfold jumpB bRow dipoleH
  rw [sub_nonneg]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) t]

lemma a_inc {y t : ℕ} (ht : t < y) : jumpA y t ≤ 0 := by
  have p : 0 < (y:ℝ) := by exact_mod_cast (show 0 < y by omega)
  have le : (t:ℝ)+1 ≤ y := by exact_mod_cast ht
  unfold jumpA aRow dipoleH
  rw [sub_nonpos,div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have diff : (0:ℝ) ≤ (1/Real.pi)*((y:ℝ)^2-(t:ℝ)*((t:ℝ)+1)) := by
    apply mul_nonneg (by positivity)
    rw [sub_nonneg,sq]
    exact mul_le_mul (by linarith) le (by positivity) p.le
  linarith only [diff]

lemma a_dec {y t : ℕ} (hy : 1 ≤ y) (ht : y ≤ t) : 0 ≤ jumpA y t := by
  have p : 0 < (y:ℝ) := by exact_mod_cast (show 0 < y by omega)
  have le : (y:ℝ) ≤ t := by exact_mod_cast ht
  unfold jumpA aRow dipoleH
  rw [sub_nonneg,div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have diff : (0:ℝ) ≤ (1/Real.pi)*((t:ℝ)*((t:ℝ)+1)-(y:ℝ)^2) := by
    apply mul_nonneg (by positivity)
    rw [sub_nonneg,sq]
    exact mul_le_mul le (by linarith) p.le (by positivity)
  linarith only [diff]

lemma a_climb {y : ℕ} (L : ℕ) (h : L ≤ y) :
    (∑ t ∈ range L, |jumpA y t|) = aRow y L := by
  induction L with
  | zero => rw [sum_range_zero,a_zero]
  | succ L ih =>
    rw [sum_range_succ,ih (by omega),abs_of_nonpos (a_inc h),jumpA]
    ring

lemma a_variation {y : ℕ} (hy : 1 ≤ y) (L : ℕ) :
    (∑ t ∈ range L, |jumpA y t|) + aRow y L ≤ (1/Real.pi)/(y:ℝ) := by
  by_cases h : L ≤ y
  · have le := sum_le_sum_of_subset_of_nonneg (range_mono h)
      (f := fun t => |jumpA y t|) (fun _ _ _ => abs_nonneg _)
    have a := a_climb L h
    have b := a_climb y (le_refl y)
    linarith only [le,a,b,a_peak y hy]
  · have t : y ≤ L := by omega
    clear h
    induction L,t using Nat.le_induction with
    | base => rw [a_climb _ le_rfl,← two_mul,a_peak _ hy]
    | succ L h ih =>
      rw [sum_range_succ,abs_of_nonneg (a_dec hy h),jumpA]
      linarith only [ih]

lemma telescope {f : ℕ → ℝ} (L : ℕ) :
    (∑ t ∈ range L, (f t - f (t+1))) = f 0 - f L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ,ih]
    ring

/-- Exact envelope on every finite row, no constraints on the four
independent binary labels. The same statement holds for labels in [0,1]. -/
theorem row_bound {y : ℕ} (hy : 1 ≤ y) (L : ℕ) (d e : ℕ → ℝ)
    (ad : ∀ t, |d t - 1| ≤ 1) (ae : ∀ t, |e t| ≤ 1) :
    |∑ t ∈ range L, (d t * jumpA y t + e t * jumpB y t)| ≤
      (2/Real.pi)/(y:ℝ) := by
  have p : 0 < (y:ℝ) := by exact_mod_cast (show 0 < y by omega)
  have centered (t : ℕ) :
      |d t*jumpA y t+e t*jumpB y t-jumpA y t| ≤ |jumpA y t| + jumpB y t := by
    rw [show d t*jumpA y t+e t*jumpB y t-jumpA y t =
        (d t-1)*jumpA y t+e t*jumpB y t by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (b_mono p t)]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (ad t))
      (mul_le_of_le_one_left (b_mono p t) (ae t))
  have bound := (abs_sum_le_sum_abs
    (fun t => d t*jumpA y t+e t*jumpB y t-jumpA y t) (range L)).trans
      (sum_le_sum (fun t _ => centered t))
  have tA : (∑ t ∈ range L, jumpA y t) = -aRow y L := by
    unfold jumpA
    rw [telescope,a_zero,zero_sub]
  have tB : (∑ t ∈ range L, jumpB y t) = (1/Real.pi)/(y:ℝ) - bRow y L := by
    unfold jumpB
    rw [telescope,b_zero p]
  rw [sum_sub_distrib,tA] at bound
  simp only [sum_add_distrib,tB] at bound ⊢
  rw [abs_le] at bound ⊢
  have a := a_variation hy L
  have b := b_nonneg p.le L
  have c := a_nonneg (y:ℝ) L
  rw [show (2/Real.pi)/(y:ℝ) = 2*((1/Real.pi)/(y:ℝ)) by ring]
  constructor <;> linarith only [a,b,c,bound]

end RotorMode
end
#print axioms RotorMode.row_bound
