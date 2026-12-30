import Strip

/-!
A uniform bound on the low-strip average for arbitrary endpoint labels.
The Cauchy primitive telescopes exactly in the observation site.
Liuning Peng (@Magicalliuning), OpenAI Codex, Apache-2.0.
-/
noncomputable section
namespace RotorMode
open Finset RotorDual

def interval (m : ℤ) (H : ℕ) := (range H).image (fun i : ℕ => m-(i:ℤ))

lemma obs_inj (m : ℤ) (H : ℕ) :
    Set.InjOn (fun i : ℕ => m-(i:ℤ)) (range H : Set ℕ) := by
  intro i _ j _ eq
  dsimp only at eq
  omega

lemma interval_card (m : ℤ) (H : ℕ) : (interval m H).card = H := by
  rw [interval,card_image_of_injOn (obs_inj _ _),card_range]

lemma jump_total (m : ℤ) (H : ℕ) (a : ℕ) (p : Pt) :
    ∑ j ∈ interval m H, jump j a p = prim m a p - prim (m-H) a p := by
  let g := fun i : ℕ => -prim (m-i) a p
  rw [interval,sum_image (obs_inj _ _)]
  calc
    _ = ∑ i ∈ range H, (g (i+1)-g i) := by
      apply sum_congr rfl
      intro i _
      rw [jump,show m-i-1=m-((i+1:ℕ):ℤ) by omega]
      dsimp only [g]
      ring
    _ = _ := by rw [sum_range_sub];simp [g];ring

lemma low_mean (m : ℤ) (H : ℕ) (hh : 1 ≤ H) (d : Pt → ℕ) (S : Finset Pt)
    (sup : ∀ p ∈ S, 1 ≤ p.2 ∧ p.2 ≤ H) :
    |∑ j ∈ interval m H, ∑ p ∈ S, angular j (d p) p| ≤ 176*H := by
  have a : |∑ j ∈ interval m H, ∑ p ∈ S, jump j (d p) p| ≤ 31*H := by
    rw [sum_comm]
    simp only [jump_total]
    exact (abs_sum_le_sum_abs _ _).trans (strip_ends m (m-H) d S hh (by omega) sup)
  have b : |∑ j ∈ interval m H, ∑ p ∈ S, (angular j (d p) p - jump j (d p) p)| ≤
      (H:ℝ)*145 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    convert (sum_le_sum (s:=interval m H) (fun j _ =>
      (abs_sum_le_sum_abs _ _).trans (jump_error j d S (fun _ hp => (sup _ hp).1)))) using 1
    rw [sum_const,nsmul_eq_mul,interval_card]
  simp only [sum_sub_distrib] at b
  rw [abs_le] at a b ⊢
  constructor <;> linarith only [a,b]

end RotorMode
end
#print axioms RotorMode.jump_total
#print axioms RotorMode.low_mean
