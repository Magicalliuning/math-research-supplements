import TimeWindow
import WindowCone
import StripMean

/-!
A block of h consecutive walkers can be tested on the scale sqrt h,
regardless of when the block starts. The compensating interval is chosen
away from the source even if the target coincides with it.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorMode
open Finset RotorDual OMA.S_oeis_a402155
open RotorWindow (receipt band positive missed)
open RotorLog (Ginf Ginf_row1 Ginf_dipole_err dipoleH)

lemma block_eq (a h : ℕ) (j : ℤ) :
    block a h j = err (a+h) j - err a j := by
  unfold block hits err
  push_cast
  ring

lemma mass_receipt (a h : ℕ) (A : Finset ℤ) :
    0 ≤ ∑ j ∈ A, receipt a h j ∧ (∑ j ∈ A, receipt a h j) ≤ h := by
  simpa only [hits,Int.cast_sub,Int.cast_natCast,receipt] using massR A a h

lemma outside_receipts {h H : ℕ} (a : ℕ) (A : Finset ℤ)
    (hh : 1 ≤ H) (hz : h ≤ H^2) (out : ∀ j ∈ A, (H:ℤ) < |j|) :
    (∑ j ∈ A, receipt a h j) ≤ 5*(H:ℝ) := by
  have d : Disjoint A (band H) := by
    rw [disjoint_left]
    intro j hj hk
    have t : |j| ≤ (H:ℤ) := abs_le.mpr (mem_Icc.mp hk)
    exact (out j hj).not_ge t
  have e := (mass_receipt a h (A ∪ band H)).2
  rw [sum_union d] at e
  have u : 2*(h:ℝ)/H ≤ 2*(H:ℝ) := by
    rw [div_le_iff₀ (by positivity : 0 < (H:ℝ))]
    linarith only [show (h:ℝ) ≤ (H:ℝ)^2 by exact_mod_cast hz]
  linarith only [missed a h H hh,e,u,Nat.cast_nonneg (α:=ℝ) H]

lemma outside_mass {h H : ℕ} {x : ℤ} (hh : 1 ≤ H)
    (hz : h ≤ H^2) (out : (H:ℤ) < |x|) : (h:ℝ)*q x ≤ 100001 := by
  have eq : Ginf (x,1) = q x := Ginf_row1 x
  have e := Ginf_dipole_err (x:=x) (y:=1) le_rfl
  have y : (H:ℝ) ≤ |(x:ℝ)| := by exact_mod_cast out.le
  have lo : (1:ℝ) ≤ H := by exact_mod_cast hh
  have pos : 0 < (H:ℝ) := by positivity
  rw [eq,Int.cast_one,max_eq_left (lo.trans y)] at e
  have err' : 100000 / |(x:ℝ)| ^ 3 ≤ 100000/(H:ℝ)^2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have z := pow_le_pow_left₀ pos.le y 3
    exact le_trans (by nlinarith [mul_nonneg (sq_nonneg (H:ℝ)) (sub_nonneg.mpr lo)] :
      (H:ℝ)^2 ≤ (H:ℝ)^3) z
  have base : dipoleH x 1 ≤ 1/(H:ℝ)^2 := by
    have z := pow_le_pow_left₀ pos.le y 2
    rw [sq_abs] at z
    rw [dipoleH,mul_one]
    exact le_trans (div_le_div_of_nonneg_left (by positivity : 0 ≤ 1/Real.pi)
        (by positivity : 0 < (H:ℝ)^2) (show (H:ℝ)^2 ≤ (x:ℝ)^2+(1:ℝ)^2 by linarith))
      (div_le_div_of_nonneg_right (by rw [div_le_one Real.pi_pos];linarith [Real.pi_gt_three]) (by positivity))
  have b : q x ≤ 100001/(H:ℝ)^2 := by
    have sh : 100001/(H:ℝ)^2 = 100000/(H:ℝ)^2 + 1/(H:ℝ)^2 := by ring
    linarith only [sh,(abs_le.mp e).2,base,err']
  calc
    _ ≤ (h:ℝ)*(100001/(H:ℝ)^2) := mul_le_mul_of_nonneg_left b (by positivity)
    _ ≤ (H:ℝ)^2*(100001/(H:ℝ)^2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hz) (by positivity)
    _ = _ := by field_simp

theorem outside_average {h H : ℕ} (a : ℕ) (m : ℤ) (hh : 1 ≤ H)
    (hz : h ≤ H^2) (out : ∀ j ∈ interval m H, (H:ℤ) < |j|) :
    |∑ j ∈ interval m H, block a h j| ≤ 100001*(H:ℝ) := by
  have a₁ := outside_receipts a _ hh hz out
  have a₂ := (mass_receipt a h (interval m H)).1
  have a₃ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) (probability_mass (interval m H)).1
  have a₄ := sum_le_sum (s:=interval m H) (fun j hj => outside_mass hh hz (out j hj))
  rw [sum_const,nsmul_eq_mul,interval_card,← mul_sum] at a₄
  have e (j : ℤ) : block a h j = receipt a h j - (h:ℝ)*q j := by simp [block,hits,receipt]
  simp only [e,sum_sub_distrib,← mul_sum]
  rw [abs_le]
  constructor <;> linarith only [a₁,a₂,a₃,a₄,Nat.cast_nonneg (α:=ℝ) H]

def probe (m : ℤ) (H : ℕ) : ℤ := if 0 ≤ m then m+2*H else m-2*H

lemma probe_position (m : ℤ) (H : ℕ) (j : ℤ) (hj : j ∈ interval (probe m H) H) :
    (H:ℤ) < |j| ∧ (m-j).natAbs ≤ 3*H := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  rw [mem_range] at hi
  rw [lt_abs]
  unfold probe
  split <;> omega

def roofPatch (n H : ℕ) (m : ℤ) :=
  ∑ᶠ p : Pt, if 1 ≤ p.2 ∧ p.2 ≤ (H:ℤ) then angular m (U n p) p else 0

lemma roof_sum {B : ℤ} {n : ℕ} (b : Fits B n) (H : ℕ) (m : ℤ) :
    roofPatch n H m = sumPatch (U n)
      (((faces B).filter fun p => 1 ≤ p.2).filter fun p => p.2 ≤ (H:ℤ)) m := by
  let S := ((faces B).filter fun p => 1 ≤ p.2).filter fun p => p.2 ≤ (H:ℤ)
  let f (p : Pt) := if 1 ≤ p.2 ∧ p.2 ≤ (H:ℤ) then angular m (U n p) p else 0
  have e : roofPatch n H m = ∑ p ∈ S, f p := by
    apply finsum_eq_sum_of_support_subset
    intro p hp
    change f p ≠ 0 at hp
    have u : U n p ≠ 0 := by
      intro z
      simp [f,z,(empty_phase m p).1] at hp
    have hy : 1 ≤ p.2 ∧ p.2 ≤ (H:ℤ) := by
      by_contra no
      exact hp (if_neg no)
    have d := b.2 p u
    change p ∈ S
    simp only [S,mem_filter,faces,mem_product,mem_Icc]
    omega
  rw [e]
  apply sum_congr rfl
  intro p hp
  exact if_pos ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩

lemma roof_bound (n H : ℕ) (m : ℤ) (hh : 1 ≤ H) :
    |roofPatch n H m| ≤ (2/Real.pi)*(1+Real.log (H:ℝ)) + 5196 := by
  obtain ⟨B,h⟩ := large n
  rw [roof_sum (h B le_rfl)]
  exact short_rows m _ _ hh (fun _ hp =>
    ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩)

end RotorMode
end
#print axioms RotorMode.outside_average
#print axioms RotorMode.roof_bound
