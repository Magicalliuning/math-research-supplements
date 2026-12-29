import LogWindows

/-!
# Descent failure survives every attained guarded extension

Liuning Peng (Magicalliuning), with OpenAI Codex.
-/
open OMA.S_oeis_a303462 Erasure
namespace Suffix303

/-- A right extension beginning with a nonzero digit can be removed
from an attained word, even if there are zeros later in the extension. -/
theorem strip_tail {x w t : ℕ} (wlo : 10^t ≤ w) (whi : w < 10^(t+1))
    (hx : values (10^(t+1)*x+w)) : values x := by
  by_cases hz : x = 0
  · exact Or.inl hz
  have wp : 0 < w := lt_of_lt_of_le (by positivity) wlo
  have len : (word w).length = t+1 := by
    simp only [word,List.length_reverse]
    have big := (Nat.digits_length_le_iff (by decide : 1 < 10) w).mpr whi
    have small : ¬ (Nat.digits 10 w).length ≤ t := fun h =>
      wlo.not_gt ((Nat.digits_length_le_iff (by decide : 1 < 10) w).mp h)
    omega
  rcases hx with bad|⟨i,hi⟩
  · omega
  have eq : a (i+1) = appendBlock w x := by rw [appendBlock,len,hi]
  obtain ⟨j,_,hj⟩ := append_earlier wp (Nat.pos_of_ne_zero hz) eq
  exact Or.inr ⟨j,hj⟩

/-- A strictly smaller witness for the extended value would truncate
to a strictly smaller witness at the original width. -/
theorem extend_stuck {x w t : ℕ} (h : Stuck x) (wlo : 10^t ≤ w) (whi : w < 10^(t+1)) :
    Stuck (10^(t+1)*x+w) := by
  obtain ⟨d,lo,hi,nz,bad⟩ := h
  let B := 10^(t+1)
  let D := 10^d
  have bp : 0 < B := by unfold B;positivity
  have lt : w < B := whi
  have dp : 0 < D := by unfold D;positivity
  have div : (B*x+w)/B=x := by
    rw [add_comm,Nat.add_mul_div_left _ _ bp,Nat.div_eq_of_lt lt,zero_add]
  have md : (B*x+w)%B=w := by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt lt]
  have eq : 10^(d+(t+1)) = B*D := by unfold B D;rw [pow_add,mul_comm]
  refine ⟨d+(t+1),?_,?_,?_,?_⟩
  · rw [eq]
    exact (Nat.mul_le_mul_left B lo).trans (Nat.le_add_right _ _)
  · rw [show d+(t+1)+1 = (t+1)+(d+1) by omega,pow_add (10:ℕ) (t+1) (d+1)]
    have e := Nat.mul_le_mul_left B (show x+1 ≤ 10^(d+1) from hi)
    rw [Nat.mul_succ] at e
    exact lt_of_lt_of_le (Nat.add_lt_add_left lt _) e
  · rw [eq]
    change 0 < (B*x+w)%(B*D)
    have e : (B*x+w)%(B*D)/B = x%D := by rw [Nat.mod_mul_right_div_self,div]
    have ne : 0 < x%D := nz
    exact Nat.pos_of_ne_zero (fun h0 => by rw [h0,Nat.zero_div] at e;omega)
  · intro y ylt ye vy
    rw [eq] at ye
    change y < B*x+w at ylt
    change y%(B*D) = (B*x+w)%(B*D) at ye
    have rem : y%B = w := by
      rw [←Nat.mod_mul_right_mod y B D, ye, Nat.mod_mul_right_mod,md]
    have yd : y = B*(y/B)+w := by rw [←rem,Nat.div_add_mod]
    have less : y/B < x := by
      by_contra! h
      have := Nat.mul_le_mul_left B h
      omega
    have match' : y/B%D = x%D := by
      rw [←Nat.mod_mul_right_div_self,ye,Nat.mod_mul_right_div_self,div]
    apply bad (y/B) less match'
    apply strip_tail wlo whi
    rw [←show y = 10^(t+1)*(y/B)+w from yd]
    exact vy

theorem stuck_width {x d e : ℕ} (lo : 10^d ≤ x) (hi : x < 10^(d+1))
    (lo' : 10^e ≤ x) (hi' : x < 10^(e+1)) : d = e := by
  rcases lt_trichotomy d e with h|h|h
  · exact False.elim (hi.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 10)
      (show d+1 ≤ e from h)).trans lo'))
  · exact h
  · exact False.elim (hi'.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 10)
      (show e+1 ≤ d from h)).trans lo))

end Suffix303
#print axioms Suffix303.extend_stuck
