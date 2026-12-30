import HighBand

/-!
A finite terminal-arrow comparison at the spatial scale of the duration.
For arbitrarily late windows only a square of side O(sqrt h) is needed.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorMode
open Finset RotorDual OMA.S_oeis_a402155

def horizon (m : ℤ) (H : ℕ) :=
  Icc (m-(H:ℤ)) (m+H) ×ˢ Icc (1:ℤ) H

def localMode (n H : ℕ) (m : ℤ) :=
  ∑ p ∈ horizon m H, angular m (arrow n p) p

lemma angle_arrow (n : ℕ) (m : ℤ) (p : Pt) :
    angular m (arrow n p) p = angular m (U n p) p := by
  simp only [angular,arrow_eq,tag,Nat.mod_mod]

lemma angular_decay (m : ℤ) (a : ℕ) (p : Pt) (hy : 1 ≤ p.2) (h : 1 ≤ rad m p) :
    |angular m a p| ≤ 1/(rad m p:ℝ)^2 := by
  rw [complex_cell]
  refine (proj_small _ _).trans ?_
  rw [norm_inv,norm_pow,← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (lower_zeta m p hy) 2)

theorem horizontal_cut (n H : ℕ) (m : ℤ) (hh : 1 ≤ H) :
    |roofPatch n H m - localMode n H m| ≤ 4 := by
  obtain ⟨B,u⟩ := large n
  let R := max B (m.natAbs+H:ℕ)
  have b := u R (le_max_left _ _)
  have le : ((m.natAbs+H:ℕ):ℤ) ≤ R := le_max_right _ _
  let S := ((faces R).filter fun p => 1 ≤ p.2).filter fun p => p.2 ≤ (H:ℤ)
  have sub : horizon m H ⊆ S := by
    intro p hp
    simp only [S,faces,horizon,mem_filter,mem_product,mem_Icc] at hp ⊢
    omega
  let f (p : Pt) := angular m (U n p) p
  have bound := far_strip m f (C:=1) zero_le_one (S \ horizon m H) hh H le_rfl (by
    intro p hp
    obtain ⟨g,o⟩ := mem_sdiff.mp hp
    have z : 1 ≤ p.2 ∧ p.2 ≤ H :=
      ⟨(mem_filter.mp (mem_filter.mp g).1).2,(mem_filter.mp g).2⟩
    have high : H ≤ rad m p := by
      simp only [horizon,mem_product,mem_Icc] at o
      unfold rad
      omega
    exact ⟨z.1,z.2,high,angular_decay m _ p z.1 (hh.trans high)⟩)
  have pos : 0 < (H:ℝ) := by positivity
  have e : (4:ℝ)*H*1/H = 4 := by field_simp
  rw [e] at bound
  rw [roof_sum b]
  simp only [localMode,angle_arrow]
  change |(∑ p ∈ S, f p) - ∑ p ∈ horizon m H, f p| ≤ 4
  rw [← sum_sdiff_eq_sub sub]
  exact (abs_sum_le_sum_abs _ _).trans bound

theorem finite_window (a h H : ℕ) (m : ℤ) (hh : 4 ≤ H) (hz : h ≤ H^2) :
    |(c (a+h) m:ℝ)-c a m-h*q m + localMode (a+h) H m - localMode a H m| ≤ 50225045 := by
  have u := high_increment a h H m hh hz
  have x := horizontal_cut (a+h) H m (by omega)
  have y := horizontal_cut a H m (by omega)
  unfold remHigh err at u
  push_cast at u
  rw [abs_le] at u x y ⊢
  constructor <;> linarith only [u,x,y]

lemma local_congr {a b H : ℕ} {m : ℤ}
    (eq : ∀ p ∈ horizon m H, arrow a p = arrow b p) :
    localMode a H m = localMode b H m :=
  sum_congr rfl (fun p h => by rw [eq p h])

theorem return_window (a h H : ℕ) (m : ℤ) (hh : 4 ≤ H) (hz : h ≤ H^2)
    (ret : ∀ p ∈ horizon m H, arrow a p = arrow (a+h) p) :
    |(c (a+h) m:ℝ)-c a m-h*q m| ≤ 50225045 := by
  have z := finite_window a h H m hh hz
  rwa [← local_congr ret,add_sub_cancel_right] at z

/-- The common start and end patterns need not agree with each other.
Only the corresponding endpoints of the two windows have to match. -/
theorem matched_window (a b h H : ℕ) (m : ℤ) (hh : 4 ≤ H) (hz : h ≤ H^2)
    (start : ∀ p ∈ horizon m H, arrow a p = arrow b p)
    (finish : ∀ p ∈ horizon m H, arrow (a+h) p = arrow (b+h) p) :
    |((c (a+h) m:ℤ)-c a m) - ((c (b+h) m:ℤ)-c b m)| ≤ 100450090 := by
  have x := finite_window a h H m hh hz
  have y := finite_window b h H m hh hz
  rw [local_congr start,local_congr finish] at x
  have z : |((c (a+h) m:ℝ)-c a m) - ((c (b+h) m:ℝ)-c b m)| ≤ 100450090 := by
    rw [abs_le] at x y ⊢
    constructor <;> linarith only [x,y]
  exact_mod_cast z

theorem orbit_criterion (m : ℤ) :
    (∃ C : ℝ, ∀ n : ℕ, |(c n m:ℝ)-n*q m| ≤ C) ↔
    (∃ C : ℝ, ∀ a h H : ℕ, 4 ≤ H → h ≤ H^2 →
      |localMode (a+h) H m - localMode a H m| ≤ C) := by
  constructor
  · rintro ⟨C,k⟩
    refine ⟨2*C+50225045,fun a h H hh hz => ?_⟩
    have u := finite_window a h H m hh hz
    have s := k a
    have t := k (a+h)
    push_cast at t
    rw [abs_le] at u s t ⊢
    constructor <;> linarith only [u,s,t]
  · rintro ⟨C,k⟩
    refine ⟨C+50225045,fun n => ?_⟩
    have u := finite_window 0 n (n+4) m (by omega) (by nlinarith)
    have v := k 0 n (n+4) (by omega) (by nlinarith)
    have z : c 0 m = 0 := by simp [c]
    rw [zero_add,z,Nat.cast_zero,sub_zero] at u
    rw [zero_add] at v
    rw [abs_le] at u v ⊢
    constructor <;> linarith only [u,v]

end RotorMode
end
#print axioms RotorMode.finite_window
#print axioms RotorMode.return_window
#print axioms RotorMode.matched_window
#print axioms RotorMode.orbit_criterion
