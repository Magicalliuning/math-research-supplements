import EnergyBox

/-!
An exact interior/tail decomposition for the energy deficit. The
remainder is independent of the chosen integer optimizer.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
The two comparison inequalities replace longer limiting arguments in
a draft developed with Antigravity (Gemini).
-/
noncomputable section
namespace RotorLog
open Finset OMA.S_oeis_a402155

lemma energy_cast {T : ℕ} {u : Pt → ℤ}
    (hu : RotorDual.InBox ((T:ℤ)+1) u) :
    ∑ e ∈ gridE T, rgrad (fun p => (u p:ℝ)) e ^ 2 = (RotorDual.dirichlet u:ℝ) := by
  rw [RotorDual.dirichlet_eq hu]
  push_cast
  refine sum_congr rfl fun e _ => ?_
  rw [cast_grad]

theorem deficit_split {n : ℕ} {B : ℤ} {u : Pt → ℤ}
    (hu : RotorDual.best n u) (hB : RotorDual.InBox B u) {T : ℕ} (hT : 1 ≤ T) (hBT : B ≤ (T:ℤ)) :
    deficit n = (∑ e ∈ gridE T, rgrad (fun p => (u p:ℝ)-(n:ℝ)*Ginf p) e ^ 2) +
      (n:ℝ)^2*(q 0-massE T) := by
  have off (p : Pt) (hp : p ∉ box T) : (u p:ℝ) = 0 := by
    simp [inBox_to_box hB hBT _ hp]
  have z := RotorDual.attained hu
  unfold RotorDual.objective at z
  have e : ((RotorDual.E n-(n:ℤ):ℤ):ℝ) = 2*(n:ℝ)*(u (0,1):ℝ)-(RotorDual.dirichlet u:ℝ) := by
    rw [← z]
    push_cast
    rfl
  rw [energy_split hT (w:=fun p => (u p:ℝ)) off,
    energy_cast (RotorDual.in_larger hB (show B ≤ (T:ℤ)+1 by omega)),deficit,e]
  ring

lemma deficit_lower_coarse_box {n : ℕ} {B : ℤ} {u : Pt → ℤ}
    (hu : RotorDual.best n u) (hB : RotorDual.InBox B u) {T : ℕ} (hT : 1 ≤ T) (hBT : B ≤ (T:ℤ)) :
    ∑ e ∈ edges ((T:ℤ)+1), (rgrad (fun p => (u p:ℝ)-(n:ℝ)*Ginf p) e)^2 ≤ deficit n := by
  rw [deficit_split hu hB hT hBT]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (green_energy_gap hT).1)

theorem deficit_upper_exact {N T : ℕ} (hT : 1 ≤ T) {w : Pt → ℝ}
    (hw : ∀ p, p ∉ box T → w p = 0) :
    deficit N ≤ (∑ e ∈ gridE T, (phi (rgrad w e) - rgrad w e ^ 2)) +
      (∑ e ∈ gridE T, rgrad (fun p => w p-(N:ℝ)*Ginf p) e ^ 2) +
      (N:ℝ)^2*(q 0-massE T) := by
  have off (p : Pt) (h : p ∉ RotorDual.verts ((T:ℤ)+1)) : w p = 0 := by
    apply hw
    intro hp; apply h
    simp only [box,RotorDual.verts,mem_product,mem_Icc] at hp ⊢
    omega
  have z : 2*(N:ℝ)*w (0,1)-(∑ e ∈ gridE T, phi (rgrad w e)) ≤
      ((RotorDual.E N-(N:ℤ):ℤ):ℝ) := relaxed_energy_exact N off
  rw [energy_split hT hw,sum_sub_distrib,deficit]
  linarith only [z]

lemma deficit_upper_finite_box {N Rw T : ℕ} (_hN : 1 ≤ N) (hRw : 1 ≤ Rw) (hT : Rw ≤ T)
    {w : Pt → ℝ} (hw : ∀ p, p ∉ box Rw → w p = 0) :
    deficit N ≤
      ∑ e ∈ edges ((T:ℤ)+1), (phi (rgrad w e) - (rgrad w e)^2) +
      ∑ e ∈ edges ((T:ℤ)+1), (rgrad (fun p => w p-(N:ℝ)*Ginf p) e)^2 +
      20480*(N:ℝ)^2/((T:ℝ)+1)^2 := by
  have t := hRw.trans hT
  have off (p : Pt) (h : p ∉ box T) : w p = 0 := by
    apply hw
    intro hp; apply h
    simp only [box,mem_product,mem_Icc] at hp ⊢
    omega
  refine (deficit_upper_exact t off).trans (add_le_add le_rfl ?_)
  calc
    _ ≤ (N:ℝ)^2*(20480/((T:ℝ)+1)^2) :=
      mul_le_mul_of_nonneg_left (green_energy_gap t).2 (sq_nonneg _)
    _ = _ := by ring

end RotorLog
end
#print axioms RotorLog.deficit_split
#print axioms RotorLog.deficit_lower_coarse_box
#print axioms RotorLog.deficit_upper_exact
#print axioms RotorLog.deficit_upper_finite_box
