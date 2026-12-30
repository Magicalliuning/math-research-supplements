import Escape
import OMAReductions.R_oeis_a257311_R1_H3_R1
import Upstream.A257311H2

/-! Uses @para1lel's list, occurrence and propagation results, @MatEE404's
distinctness proof and @eltociear's split. -/
namespace F02.Offset2
open OMA.S_oeis_a257311 OMA.R_oeis_a257311_R1_H3_R1

theorem walk : Walk 2 (fun i => a (i+2)) := by
  refine ⟨fun i => by rw [head_index]; have := (valid i).2.1; omega,
    fun i => by rw [head_index]; exact (valid i).2.2.2,?_,?_,?_⟩
  · intro i j e
    have := OMA.solution (show 1 ≤ i+2 by omega) (show 1 ≤ j+2 by omega)
      (congrArg (fun v => v-2) e)
    omega
  · intro i
    rw [head_index, head_index]
    exact (step i).2
  · intro i m big prime fresh g
    rw [head_index] at big g
    change 5 < m at big
    rw [head_index]
    change OMA.S_oeis_a257311.next (terms i) ≤ m
    apply Nat.sInf_le
    refine ⟨by omega,prime,?_,g⟩
    have hist (t : ℕ) (mem : m ∈ terms t) : ∃ j ≤ t, a (j+2) = m := by
      induction t with
      | zero =>
        simp [terms] at mem
        omega
      | succ t ih =>
        rw [terms,List.mem_cons] at mem
        rcases mem with e | e
        · exact ⟨t+1,le_rfl,by rw [head_index]; exact e.symm⟩
        · obtain ⟨j,hj,v⟩ := ih e
          exact ⟨j,by omega,v⟩
    intro hm
    obtain ⟨j,hj,v⟩ := hist i hm
    exact fresh j hj v

theorem from_recurrence (hr : Recurs (fun i => a (i+2))) : type_of% @OMA.S_oeis_a257311.main := by
  apply OMA.R_oeis_a257311_R1.main (fun n hn => (OMA.A257311K.a_good n hn).2) OMA.solution
  obtain ⟨p,pr,inf⟩ := hr
  change ∀ N, ∃ i ≥ N, p ∣ a (i+2) at inf
  obtain ⟨i,_,d⟩ := inf 0
  rw [head_index] at d
  have odd := (valid i).2.2.1.of_dvd_nat d
  have large : 3 ≤ p := by have := pr.two_le; have := Nat.odd_iff.mp odd; omega
  intro r prime
  change r.Prime at prime
  rcases prime.eq_two_or_odd with rfl | ho
  · exact ⟨1,show 1 ≤ 1 by omega,by simp [a,terms]⟩
  have r3 : 3 ≤ r := by have := prime.two_le; omega
  have many (A : ℕ) : ∃ j, A < (terms j).headD 0 ∧ p ∣ (terms j).headD 0 := by
    obtain ⟨N,hN⟩ := escape A
    obtain ⟨j,hj,dj⟩ := inf N
    exact ⟨j,hN j hj,by rwa [head_index] at dj⟩
  obtain ⟨j,hj⟩ := spread p (r+2) large odd (by omega) (by rw [Nat.odd_iff]; omega)
    (by simpa) many
  exact ⟨j+2,show 1 ≤ j+2 by omega,by simp only [head_index,hj,Nat.add_sub_cancel]⟩

theorem conditional (crit : Criterion 2) : type_of% @OMA.S_oeis_a257311.main :=
  from_recurrence (walk.recurs crit)
end F02.Offset2
#print axioms F02.Offset2.conditional
