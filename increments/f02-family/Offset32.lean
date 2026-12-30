import Escape
import OMAReductions.R_oeis_a257315_R1

/-! The well-definedness and single-prime propagation input is @eoin-or's
A257315.R1. The only use of the statement's main declaration is its type. -/
namespace F02.Offset32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1

theorem walk : Walk 32 (fun i => a (i+2)) := by
  refine ⟨fun i => by have := (a_odd_and_ge_35 (by omega : 2 ≤ i+2)).2; omega,
    fun i => sub_32_mapsTo (Set.mem_Ici.mpr (by omega : 1 ≤ i+2)), ?_,
    fun i => (a_step_props (by omega : 2 ≤ i+2)).2.1, ?_⟩
  · intro i j e
    have := a_injOn (Set.mem_Ici.mpr (by omega : 1 ≤ i+2))
      (Set.mem_Ici.mpr (by omega : 1 ≤ j+2)) e
    omega
  · intro i m big prime fresh g
    have e1 : a 1 = 34 := rfl
    have e2 : a (0+2) = 35 := rfl
    apply (a_step_props (by omega : 2 ≤ i+2)).2.2 m ⟨m-32,prime,by omega⟩ _ g
    rw [mem_L_iff_exists_a]
    rintro ⟨j,hj,lim,e⟩
    rcases eq_or_lt_of_le hj with rfl | lt
    · omega
    exact fresh (j-2) (by omega) (by rwa [Nat.sub_add_cancel (by omega : 2 ≤ j)])

theorem from_recurrence (recurs : Recurs (fun i => a (i+2))) :
    type_of% @OMA.S_oeis_a257315.main := by
  apply bijOn_of_exists_prime_infinite_dvd
  obtain ⟨p,hp,inf⟩ := recurs
  refine ⟨p,hp,Set.infinite_iff_exists_gt.mpr fun N => ?_⟩
  obtain ⟨i,hi,div⟩ := inf N
  exact ⟨i+2,⟨by omega,div⟩,by omega⟩

theorem conditional (crit : Criterion 32) : type_of% @OMA.S_oeis_a257315.main :=
  from_recurrence (walk.recurs crit)

end F02.Offset32
#print axioms F02.Offset32.conditional
