import ExpScale

/-! Uniform exponential bound when a light-density estimate is available. -/
noncomputable section
open Finset FairCube Real
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
variable {n H : ℕ} {A t : ℝ}

def Late (n H : ℕ) (A t : ℝ) := ∀ W R : Edges n, (R.card:ℝ) ≤ A^(H+5)*avg R W components →
    avg R W (fun x => exp (t*components x)) ≤ exp (A^(H+1)*avg R W components/2)

lemma exp_induction (s : Fin n) (ha : 2 ≤ A) (hp : 2*(wide (H+4))^2 ≤ A)
    (hl : Late n H A t) (W R : Edges n) (y : ℝ) (hy : A ≤ y) :
    avg R W (fun x => exp (t*components x)) ≤ exp (major H A y (avg R W components) R.card) := by
  induction R using Finset.strongInductionOn generalizing W y with
  | _ R ih =>
    have hu : 0 < avg R W components := by linarith only [(region_law s).mean R W]
    rcases le_or_gt (R.card:ℝ) (A^(H+5)*avg R W components) with hm|hm
    · exact (hl W R hm).trans (exp_le_exp.mpr (major_min ha hy hu.le (by positivity)))
    obtain ⟨w,hw,hc,hv⟩ := adjust_scale ha hu hm hy
    apply le_trans _ (exp_le_exp.mpr hv)
    have h₁ : avg R W components ≤ R.card := by
      have hb := one_le_pow₀ (by linarith : 1 ≤ A) (n := H+5)
      linarith only [hm,mul_le_mul_of_nonneg_right hb hu.le]
    obtain ⟨e,he,hj,hg⟩ := power_pick s W R (H+4) (y := w) (by linarith) h₁ hc
    have h₂ := ih _ (erase_ssubset he) W w hw
    have h₃ := ih _ (erase_ssubset he) (insert e W) w hw
    have h₄ : avg (R.erase e) W components =
        avg R W components + jump R W components e := by
      rw [jump,← forced W components he]
      linarith only [FairCube.split W components he]
    have h₅ : avg (R.erase e) (insert e W) components =
        avg R W components - jump R W components e := by
      rw [jump,forced W components he]; ring
    rw [h₄,card_erase_of_mem he,Nat.cast_sub (card_pos.mpr ⟨e,he⟩),Nat.cast_one] at h₂
    rw [h₅,card_erase_of_mem he,Nat.cast_sub (card_pos.mpr ⟨e,he⟩),Nat.cast_one] at h₃
    have hh := major_step (u := avg R W components) (m := R.card) ha hw hp hj hg
    have hh' := (add_le_add h₂ h₃).trans hh
    rw [FairCube.split W _ he] at hh'
    exact le_of_mul_le_mul_left hh' (by norm_num)

theorem exp_bound (s : Fin n) (ha : 2 ≤ A) (hp : 2*wide (H+4)^2 ≤ A)
    (hl : Late n H A t) (W R : Edges n) :
    avg R W (fun x => exp (t*components x)) ≤ exp (A^(H+1)*avg R W components) := by
  have hu : 0 < avg R W components := by linarith only [(region_law s).mean R W]
  have ha' : 0 < A := by linarith
  rcases le_or_gt (R.card:ℝ) (A^(H+5)*avg R W components) with hm|hm
  · exact (hl W R hm).trans (exp_le_exp.mpr (by
      linarith only [show 0 ≤ A^(H+1)*avg R W components by positivity]))
  obtain ⟨z,hz,_,he⟩ := major_scale ha hu hm
  apply (exp_induction s ha hp hl W R z hz).trans
  rw [he]
  apply exp_le_exp.mpr
  have hz' := ha'.trans_le hz
  exact mul_le_mul_of_nonneg_left
    (by linarith only [mul_nonneg (by positivity : 0 ≤ 1/(2*z)) hu.le]) (by positivity)

#print axioms exp_bound
end OMA.S_half_connected_spanning_subgraphs.CutFlower
