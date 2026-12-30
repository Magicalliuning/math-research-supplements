import Adapters
import OMAReductions.R_oeis_a257312_R1

/-! Uses @survexman's reduction, including the existing propagation lemma. -/
namespace F02.Offset4
open OMA.S_oeis_a257312 OMA.R_oeis_a257312_R1

theorem walk : Walk 4 (fun i => a (i+2)) := by
  refine ⟨fun i => by have := a_ge (i+2) (by omega); omega,
    fun i => a_prime _ (by omega),fun i j e => by have := a_inj e; omega,?_,?_⟩
  · intro i
    rw [a_succ, a_two]
    exact (Nat.sInf_mem (S_nonempty i (inv i).1)).2.2
  · intro i m big prime fresh g
    rw [a_succ]
    rw [a_two] at g
    apply Nat.sInf_le
    refine ⟨prime,?_,g⟩
    intro hm
    obtain ⟨j,hj,le,e⟩ := mem_a i m hm
    rcases eq_or_lt_of_le hj with rfl | lt
    · have e1 : a 1 = 6 := by simp [a]
      have e2 : a (0+2) = 7 := by simp [a,f]
      omega
    exact fresh (j-2) (by omega) (by rwa [Nat.sub_add_cancel (by omega : 2 ≤ j)])

theorem from_recurrence (hr : Recurs (fun i => a (i+2))) : type_of% @OMA.S_oeis_a257312.main :=
  OMA.R_oeis_a257312_R1.main
    (from_tail walk (by simp [a]) (by decide) (fun i e => by have := a_inj e; omega) hr)
    propagate

theorem conditional (crit : Criterion 4) : type_of% @OMA.S_oeis_a257312.main :=
  from_recurrence (walk.recurs crit)
end F02.Offset4
#print axioms F02.Offset4.conditional
