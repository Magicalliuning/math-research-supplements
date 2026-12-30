import BandAverage

/-!
Uniform removal of the high rows on a block of h walkers. The cutoff
only requires H^2 >= h. Both endpoint phase fields are retained.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorMode
open Finset RotorDual OMA.S_oeis_a402155

def remHigh (n H : ℕ) (m : ℤ) := err n m + roofPatch n H m

lemma side_shift (m j : ℤ) (d : Pt → ℕ) (S : Finset Pt) {H : ℕ} (hh : 4 ≤ H)
    (height : ∀ p ∈ S, (H:ℤ) < p.2) (dist : (m-j).natAbs ≤ 3*H) :
    |sumPatch d S m - sumPatch d S j| ≤ 61500 := by
  have e (u v : ℤ) (h : (u-v).natAbs ≤ H) :=
    abs_le.mp (decay_block u v d S hh height h)
  rw [abs_le]
  rcases le_total j m with a|a
  · let x := min m (j+H)
    let y := min m (j+2*H)
    have r := e m y (by dsimp only [y];omega)
    have s := e y x (by dsimp only [y,x];omega)
    have t := e x j (by dsimp only [x];omega)
    constructor <;> linarith only [r,s,t]
  · let x := min j (m+H)
    let y := min j (m+2*H)
    have r := e j y (by dsimp only [y];omega)
    have s := e y x (by dsimp only [y,x];omega)
    have t := e x m (by dsimp only [x];omega)
    constructor <;> linarith only [r,s,t]

lemma high_near (n H : ℕ) (m j : ℤ) (hh : 4 ≤ H) (dist : (m-j).natAbs ≤ 3*H) :
    |remHigh n H m - remHigh n H j| ≤ 25062342 := by
  obtain ⟨R,u⟩ := large n
  have b := u R le_rfl
  let S := (faces R).filter (fun p => 1 ≤ p.2)
  let B := S.filter (fun p => ¬p.2 ≤ (H:ℤ))
  have e (i : ℤ) : |remHigh n H i + sumPatch (U n) B i| ≤ 12500421 := by
    have q : roofPatch n H i + sumPatch (U n) B i = mode n i := by
      rw [roof_sum b,sum_mode b]
      have sub : sumPatch (U n) S i = ∑ p ∈ faces R, angular i (U n p) p := by
        apply sum_subset (filter_subset _ _)
        intro p hp bad
        have z : U n p = 0 := if_neg (fun a => bad (mem_filter.mpr ⟨hp,a⟩))
        rw [z];exact (empty_phase i p).1
      rw [← sub]
      exact sum_filter_add_sum_filter_not _ _ _
    rw [remHigh,add_assoc,q]
    exact uniform n i
  have x := abs_le.mp (e m)
  have y := abs_le.mp (e j)
  have z := abs_le.mp (side_shift m j (U n) B hh
    (fun _ hp => lt_of_not_ge (mem_filter.mp hp).2) dist)
  rw [abs_le]; constructor <;> linarith only [x,y,z]

theorem smooth_estimate (n H : ℕ) (m : ℤ) (hh : 4 ≤ H) :
    |(H:ℝ)*remHigh n H m - ∑ j ∈ interval (probe m H) H, err n j| ≤ 25062518*H := by
  let I := interval (probe m H) H
  obtain ⟨R,u⟩ := large n
  have b := u R le_rfl
  have e : |∑ j ∈ I, roofPatch n H j| ≤ 176*H := by
    simp only [roof_sum b]
    exact low_mean _ _ (by omega) _ _ (fun _ hp =>
      ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩)
  have change_i (j : ℤ) (hj : j ∈ I) :
      |remHigh n H m - remHigh n H j| ≤ 25062342 :=
    high_near n H m j hh (probe_position m H j hj).2
  have g := (abs_sum_le_sum_abs _ _).trans (sum_le_sum change_i)
  have c : I.card=H := interval_card _ _
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,c,remHigh,sum_add_distrib] at g
  rw [abs_le] at g e ⊢
  change -(25062518*(H:ℝ)) ≤ (H:ℝ)*(err n m+roofPatch n H m) - ∑ j ∈ I, err n j ∧
    (H:ℝ)*(err n m+roofPatch n H m) - (∑ j ∈ I, err n j) ≤ 25062518*H
  constructor <;> linarith only [g,e]

theorem high_increment (a h H : ℕ) (m : ℤ) (hh : 4 ≤ H) (hz : h ≤ H^2) :
    |remHigh (a+h) H m - remHigh a H m| ≤ 50225037 := by
  have r := smooth_estimate (a+h) H m hh
  have s := smooth_estimate a H m hh
  have t := outside_average a (probe m H) (by omega) hz
    (fun j hj => (probe_position m H j hj).1)
  simp only [block_eq,sum_sub_distrib] at t
  have u : 0 < (H:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ u
  rw [← abs_of_pos u,← abs_mul,abs_of_pos u]
  rw [abs_le] at r s t ⊢
  constructor <;> linarith only [r,s,t]

theorem strip_time_bound (a h H : ℕ) (m : ℤ) (hh : 4 ≤ H) (hz : h ≤ H^2) :
    |(c (a+h) m:ℝ)-c a m-h*q m| ≤
      (4/Real.pi)*(1+Real.log (H:ℝ)) + 50235429 := by
  have r := high_increment a h H m hh hz
  have x := roof_bound (a+h) H m (by omega)
  have y := roof_bound a H m (by omega)
  unfold remHigh err at r
  push_cast at r
  rw [abs_le] at r x y ⊢
  rw [show (4:ℝ)/Real.pi = 2*(2/Real.pi) by ring]
  constructor <;> linarith only [r,x,y]

theorem time_log (a h : ℕ) (m : ℤ) :
    |(c (a+h) m:ℝ)-c a m-h*q m| ≤
      (2/Real.pi)*Real.log ((h:ℝ)+1) + 50235500 := by
  let H := Nat.sqrt h + 4
  have hh : 4 ≤ H := by unfold H;omega
  have hz : h ≤ H^2 := by
    have z := Nat.lt_succ_sqrt h
    unfold H
    nlinarith
  have hpos : 0 < (H:ℝ) := by positivity
  have q := strip_time_bound a h H m hh hz
  refine q.trans ?_
  have b : (H:ℝ)^2 ≤ 32*((h:ℝ)+1) := by
    have v : (Nat.sqrt h:ℝ)*(Nat.sqrt h:ℝ) ≤ (h:ℝ) := by exact_mod_cast Nat.sqrt_le h
    unfold H
    push_cast
    nlinarith [sq_nonneg ((Nat.sqrt h:ℝ)-4),Nat.cast_nonneg (α:=ℝ) h]
  have t := Real.log_le_log (by positivity) b
  rw [Real.log_pow,Real.log_mul (by norm_num) (by positivity)] at t
  push_cast at t
  field_simp
  linarith only [t,Real.log_le_sub_one_of_pos (show (0:ℝ)<32 by norm_num),Real.pi_gt_three]

end RotorMode
end
#print axioms RotorMode.smooth_estimate
#print axioms RotorMode.high_increment
#print axioms RotorMode.time_log
