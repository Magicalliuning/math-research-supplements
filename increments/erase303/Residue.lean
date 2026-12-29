import Suffix

/-! Decimal residues along A303462. Liuning Peng, with OpenAI Codex. -/
open OMA.S_oeis_a303462 Erasure
namespace Suffix303

theorem zeros (r : ℕ) : Nat.ofDigits 10 (List.replicate r 0) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [List.replicate_succ,Nat.ofDigits,ih]

theorem residue (d m B : ℕ) (hm : m < 10^d) :
    ∃ n > B, a n % 10^d = m := by
  let v := Nat.digits 10 m
  have hv : v.length ≤ d := (Nat.digits_length_le_iff (by decide) _).mpr hm
  let f := fun j : ℕ => v.getD (d-1-j) 0
  have hf : ∀ j, f j < 10 := by
    intro j
    unfold f
    by_cases h : d-1-j < v.length
    · rw [List.getD_eq_getElem _ _ h]
      exact Nat.digits_lt_base (by decide) (List.getElem_mem _)
    rw [List.getD_eq_default _ _ (by omega)]
    decide
  obtain ⟨i,hi,o,ho,hw⟩ := every_suffix d f hf B
  let u := Nat.digits 10 (a (i+1))
  have hu : o+d = u.length := by simpa only [W,word,List.length_reverse] using ho
  have hl : (u.take d).length = d := by simp only [List.length_take];omega
  have e : u.take d = v ++ List.replicate (d-v.length) 0 := by
    apply List.ext_getElem (by rw [hl,List.length_append,List.length_replicate];omega)
    intro j h₁ h₂
    rw [hl] at h₁
    have hx := hw (d-1-j) (by omega)
    change u.reverse.getD (o+(d-1-j)) 0 = v.getD (d-1-(d-1-j)) 0 at hx
    rw [List.getD_eq_getElem _ _ (by rw [List.length_reverse];omega),List.getElem_reverse] at hx
    simp only [show u.length-1-(o+(d-1-j)) = j by omega, show d-1-(d-1-j)=j by omega] at hx
    rw [List.getElem_take,hx]
    by_cases hj : j < v.length
    · rw [List.getElem_append_left hj,List.getD_eq_getElem _ _ hj]
    · rw [List.getElem_append_right (by omega),List.getElem_replicate,List.getD_eq_default _ _ (by omega)]
  have val : Nat.ofDigits 10 (u.take d) = m := by
    rw [e,Nat.ofDigits_append,zeros,Nat.mul_zero,Nat.add_zero]
    exact Nat.ofDigits_digits _ _
  have eq : a (i+1) = Nat.ofDigits 10 (u.take d ++ u.drop d) := by
    rw [List.take_append_drop]
    exact (Nat.ofDigits_digits _ _).symm
  refine ⟨i+1,by omega,?_⟩
  rw [eq,Nat.ofDigits_append,hl,val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hm]
end Suffix303
#print axioms Suffix303.residue
