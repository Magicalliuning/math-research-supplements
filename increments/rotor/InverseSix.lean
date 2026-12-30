import Shell

/-!
Use the cubic shell estimate twice to control squared cubic errors.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorLog
open Finset RotorMode

lemma tail_inv6_sum {K : ℕ} (hK : 4 ≤ K) (A B C : ℤ) :
    ∑ x ∈ Ico (-A) B, ∑ y ∈ Ico (0 : ℤ) C,
      (if (K : ℤ) ≤ max |x| y then (1 : ℝ) / (max |(x : ℝ)| (y : ℝ)) ^ 6 else 0) ≤
      100 / (K : ℝ) ^ 4 := by
  let L := Ico (-A) B ×ˢ Ico (0:ℤ) C
  let D := L.filter (fun p : Pt => (K:ℤ) ≤ max |p.1| p.2)
  let i (p : Pt) : Pt := (p.1,p.2+1)
  let f (p : Pt) := 1/(rad 0 p:ℝ)^6
  have kp : (0:ℝ) < K := by positivity
  have coord (p : Pt) (h : p ∈ D) :
      1 ≤ (i p).2 ∧ K ≤ rad 0 (i p) ∧
      (rad 0 (i p):ℝ) = max |(p.1:ℝ)| (p.2:ℝ) := by
    obtain ⟨v,w⟩ := mem_filter.mp h
    have u := (mem_Ico.mp (mem_product.mp v).2).1
    have e : (rad 0 (i p):ℝ) = max |(p.1:ℝ)| (p.2:ℝ) := by
      unfold i;rw [rad_cast (by omega),sub_zero,add_sub_cancel_right]
    have q : (K:ℝ) ≤ (rad 0 (i p):ℝ) := by rw [e];exact_mod_cast w
    exact ⟨by dsimp [i];omega,by exact_mod_cast q,e⟩
  have e := shell_tail 0 f (C:=1/(K:ℝ)^3) (by positivity) (D.image i) K (by omega) (by
    intro p hp
    obtain ⟨q,h,rfl⟩ := mem_image.mp hp
    obtain ⟨s,u,_⟩ := coord q h
    have c : (K:ℝ) ≤ rad 0 (i q) := by exact_mod_cast u
    have pos := kp.trans_le c
    refine ⟨s,u,?_⟩
    unfold f
    rw [abs_of_nonneg (by positivity)]
    calc
      _ = (1/(rad 0 (i q):ℝ)^3)/(rad 0 (i q):ℝ)^3 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ kp.le c 3)) (by positivity))
  have inj : Set.InjOn i (↑D : Set Pt) := by
    rintro ⟨x,y⟩ _ ⟨a,b⟩ _ eq
    simpa [i] using eq
  rw [sum_image inj] at e
  have r : 10*(1/(K:ℝ)^3)/K ≤ 100/(K:ℝ)^4 := by field_simp;norm_num
  refine le_trans ?_ (e.trans r)
  rw [← sum_product']
  have eq : ∑ p ∈ D, (1:ℝ)/(max |(p.1:ℝ)| (p.2:ℝ))^6 = ∑ p ∈ D, |f (i p)| := by
    apply sum_congr rfl
    intro p hp
    unfold f
    rw [abs_of_nonneg (show 0 ≤ 1/(rad 0 (i p):ℝ)^6 by positivity),(coord p hp).2.2]
  rw [← eq]
  unfold D L
  rw [sum_filter]

end RotorLog
end
#print axioms RotorLog.tail_inv6_sum
