import Adapters
import Upstream.A257313H1

/-! Uses the existing H1 proof and @hiromarukai-maker's R1.
Read the newest value directly via the append recursion. -/
namespace F02.Offset8
open OMA.S_oeis_a257313
local notation "pick" => OMA.S_oeis_a257313.next

lemma hist (i : ℕ) : (L i).length = i+2 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [L,ih]

lemma read (i : ℕ) : a (i+2) = (L i).getLastD 1 := by
  have he : (L i).getD (i+1) 0 = (L i).getLastD 1 := by
    cases i with
    | zero => rfl
    | succ j =>
      rw [L,← hist j, List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega)]
      simp [List.getLastD_eq_getLast?]
  unfold a
  rw [L,List.getD_append _ _ _ _ (by rw [hist]; omega)]
  rw [L,List.getD_append _ _ _ _ (by rw [hist]; omega)]
  simpa using he

lemma newest (i : ℕ) : a (i+1+2) = pick (L i) := by
  rw [read,L]
  simp [List.getLastD_eq_getLast?]

lemma prev (i m : ℕ) (hm : m ∈ L i) (big : 11 < m) : ∃ j ≤ i, a (j+2) = m := by
  induction i with
  | zero => simp [L] at hm; omega
  | succ i ih =>
    rw [L,List.mem_append,List.mem_singleton] at hm
    rcases hm with old | e
    · obtain ⟨j,le,he⟩ := ih old
      exact ⟨j,by omega,he⟩
    · exact ⟨i+1,le_rfl,(newest i).trans e.symm⟩

theorem walk : Walk 8 (fun i => a (i+2)) := by
  have val (i : ℕ) : 1 < a (i+2) ∧ (a (i+2) - 8).Prime := by
    obtain ⟨p,hp,e⟩ := OMA.solution.1 (i+2) (by omega)
    rw [e,Nat.add_sub_cancel]
    exact ⟨by omega,hp⟩
  refine ⟨fun i => (val i).1,fun i => (val i).2,?_,?_,?_⟩
  · intro i j e
    have := OMA.solution.2.1 (Set.mem_Ici.mpr (by omega : 1 ≤ i+2))
      (Set.mem_Ici.mpr (by omega : 1 ≤ j+2)) e
    omega
  · intro i
    have pos := (val (i+1)).1
    rw [newest] at pos
    rw [newest,read]
    unfold OMA.S_oeis_a257313.next at pos ⊢
    exact (min_mem_of_pos _ (Nat.zero_lt_one.trans pos)).2.2
  · intro i m big prime fresh g
    rw [newest]
    rw [read] at g
    have := prime.two_le
    apply Nat.sInf_le
    refine ⟨⟨m-8,prime,by omega⟩,?_,g⟩
    intro mem
    obtain ⟨j,hj,e⟩ := prev i m mem (by simpa [a,L] using big)
    exact fresh j hj e

theorem from_recurrence (hr : Recurs (fun i => a (i+2))) : type_of% @OMA.S_oeis_a257313.main := by
  apply OMA.R_oeis_a257313_R1.main OMA.solution
  refine from_tail walk (by simp [a,L]) (by decide) (fun i e => ?_) hr
  have := OMA.solution.2.1 (Set.mem_Ici.mpr (by omega : 1 ≤ i+2)) (Set.mem_Ici.mpr le_rfl) e
  omega

theorem conditional (crit : Criterion 8) : type_of% @OMA.S_oeis_a257313.main :=
  from_recurrence (walk.recurs crit)
end F02.Offset8
#print axioms F02.Offset8.conditional
