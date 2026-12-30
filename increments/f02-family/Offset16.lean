import Adapters
import Upstream.A257314R2

/-! Use aliases for @survexman's private lemmas, appended by stage.py. -/
namespace F02.Offset16
open OMA.S_oeis_a257314 OMA.R_oeis_a257314_R2

theorem walk : Walk 16 (fun i => a (i+2)) := by
  refine ⟨fun i => by have := (f02_a_prime (i+2) (by omega)).1; omega,
    fun i => (f02_a_prime _ (by omega)).2,?_,?_,?_⟩
  · intro i j e
    have := f02_a_inj (Set.mem_Ici.mpr (by omega : 1 ≤ i+2))
      (Set.mem_Ici.mpr (by omega : 1 ≤ j+2)) e
    omega
  · intro i
    have pos := (f02_a_prime (i+1+2) (by omega)).1
    rw [f02_a_two,f02_head_succ] at pos
    rw [f02_a_two,f02_head_succ,f02_a_two]
    exact (min_mem_of_pos _ (lt_trans (by decide : 0 < 16) pos)).2.2
  · intro i m big prime fresh g
    rw [f02_a_two,f02_head_succ]
    rw [f02_a_two] at g
    apply Nat.sInf_le
    refine ⟨prime,?_,g⟩
    rw [f02_mem_f]
    rintro ⟨j,hj,le,e⟩
    rcases eq_or_lt_of_le hj with rfl | lt
    · have e1 : a 1 = 18 := by simp [a]
      have e2 : a (0+2) = 19 := by simp [a,f]
      omega
    exact fresh (j-2) (by omega) (by rwa [Nat.sub_add_cancel (by omega : 2 ≤ j)])

theorem from_recurrence (hr : Recurs (fun i => a (i+2))) : type_of% @OMA.S_oeis_a257314.main := by
  have ne (i : ℕ) : a (i+2) ≠ a 1 := by
    intro e
    have := f02_a_inj (Set.mem_Ici.mpr (by omega : 1 ≤ i+2)) (Set.mem_Ici.mpr le_rfl) e
    omega
  obtain ⟨q,hq,odd,inf⟩ := from_tail walk (by simp [a]) (by decide) ne hr
  have h3 := f02_spread hq odd Nat.prime_three (by decide) inf
  apply OMA.R_oeis_a257314_R2.main h3
  rintro ⟨N,hN⟩
  obtain ⟨j,hj,div⟩ := h3 N
  exact (hN j hj div).elim

theorem conditional (crit : Criterion 16) : type_of% @OMA.S_oeis_a257314.main :=
  from_recurrence (walk.recurs crit)
end F02.Offset16
#print axioms F02.Offset16.conditional
