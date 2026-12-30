import FiniteGrid

/-!
Even a real compact potential in the finite linear system is automatically
integral. Integer restrictions are only needed on the binary and ternary
fields. Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorGrid
open Finset RotorCycles RotorCone OMA.S_oeis_a402155
open RotorDual (Pt)

def RealSystem (n : ℕ) (v : Pt → ℝ) (d t : ZTable) : Prop :=
  (∀ p, 0 ≤ v p ∧ 0 ≤ d p ∧ d p ≤ 1 ∧ v p + (d p:ℝ) ≤ n ∧
    0 ≤ t p ∧ t p ≤ 1 + d p - d (right p)) ∧
  ((∀ p, ¬allowed n p → v p = 0 ∧ d p = 0) ∧
    (∀ p, ¬allowed n p → ¬allowed n (right p) → t p = 0)) ∧
  ∀ x y : ℤ, 1 ≤ y →
    4*v (x,y) - v (x+1,y) - v (x-1,y) - v (x,y-1) - v (x,y+1)
      + (d (x,y):ℝ) - d (x,y+1) + t (x,y) - t (x-1,y) = (injection n x y:ℝ)

variable {n : ℕ} {v : Pt → ℝ} {u d t : ZTable}

/-- Read the potential one row lower. The needed equations have height
at least two and hence no contribution from the point input. -/
theorem auto_int (h : RealSystem n v d t) (p : Pt) : ∃ r : ℤ, v p = r := by
  have top (k : ℕ) (x y : ℤ) (hy : 1 ≤ y)
      (hk : 2*(radius n:ℤ)+1 < y+k) : ∃ r : ℤ, v (x,y) = r := by
    induction k generalizing x y with
    | zero =>
      have e := (h.2.1.1 (x,y) (by simp only [allowed];omega)).1
      exact ⟨0,by simpa using e⟩
    | succ k ih =>
      obtain ⟨a,ha⟩ := ih x (y+1) (by omega) (by omega)
      obtain ⟨b,hb⟩ := ih (x+1) (y+1) (by omega) (by omega)
      obtain ⟨c,hc⟩ := ih (x-1) (y+1) (by omega) (by omega)
      obtain ⟨e,he⟩ := ih x (y+1+1) (by omega) (by omega)
      have r := h.2.2 x (y+1) (by omega)
      rw [add_sub_cancel_right,ha,hb,hc,he,injection,if_neg (by simp;omega),Int.cast_zero] at r
      refine ⟨4*a-b-c-e+d (x,y+1)-d (x,y+1+1)+t (x,y+1)-t (x-1,y+1),?_⟩
      push_cast
      linarith only [r]
  rcases p with ⟨x,y⟩
  by_cases hy : 1 ≤ y
  · exact top (2*radius n+1) x y hy (by omega)
  · have e := (h.2.1.1 (x,y) (by simp [allowed,hy])).1
    exact ⟨0,by simpa using e⟩

theorem lift_iff (u : ZTable) :
    RealSystem n (fun p => (u p:ℝ)) d t ↔ Feasible n u d t := by
  unfold RealSystem
  dsimp only
  constructor
  · rintro ⟨a,⟨b,c⟩,e⟩
    refine ⟨fun p => ?_,⟨fun p hp => ?_,c⟩,fun x y hy => ?_⟩
    · obtain ⟨i,j,k,l,r,s⟩ := a p
      exact ⟨by exact_mod_cast i,j,k,by exact_mod_cast l,r,s⟩
    · obtain ⟨i,j⟩ := b p hp
      exact ⟨by exact_mod_cast i,j⟩
    · unfold div
      exact_mod_cast e x y hy
  · rintro ⟨a,⟨b,c⟩,e⟩
    refine ⟨fun p => ?_,⟨fun p hp => ?_,c⟩,fun x y hy => ?_⟩
    · obtain ⟨i,j,k,l,r,s⟩ := a p
      exact ⟨by exact_mod_cast i,j,k,by exact_mod_cast l,r,s⟩
    · obtain ⟨i,j⟩ := b p hp
      exact ⟨by exact_mod_cast i,j⟩
    · have z := e x y hy
      unfold div at z
      exact_mod_cast z

theorem real_iff :
    RealSystem n v d t ↔ ∃ u : ZTable, v = (fun p => (u p:ℝ)) ∧ Feasible n u d t := by
  constructor
  · intro h
    choose u hu using auto_int h
    have eq : v = (fun p => (u p:ℝ)) := funext hu
    exact ⟨u,eq,(lift_iff u).mp (eq ▸ h)⟩
  · rintro ⟨u,rfl,hh⟩
    exact (lift_iff u).mpr hh

theorem real_read (h : RealSystem n v d t) (m : ℤ) :
    v (m,1) + d (m,1) = (c n m:ℝ) := by
  obtain ⟨u,rfl,b⟩ := real_iff.mp h
  have r := readout_all b m
  unfold bottom at r
  dsimp only
  exact_mod_cast r

/-- For each input one may choose any feasible witness. The continuous
variables require no rounding and the bound does not have to hold over
all choices as a hypothesis. -/
theorem existential_test :
    (∃ B : ℤ, ∀ n : ℕ, |2*((c n 0:ℤ)+c n 1)-n| ≤ B) ↔
    (∃ B : ℤ, ∀ n : ℕ, ∃ (v : Pt → ℝ) (d t : ZTable), RealSystem n v d t ∧
      |2*(v (0,1) + d (0,1) + (v (1,1) + d (1,1)))-n| ≤ (B:ℝ)) := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b,fun n => ?_⟩
    obtain ⟨u,d,t,g⟩ := solvable n
    have h := (lift_iff u).mpr g
    refine ⟨_,d,t,h,?_⟩
    rw [real_read h,real_read h]
    exact_mod_cast hb n
  · rintro ⟨b,hb⟩
    refine ⟨b,fun n => ?_⟩
    obtain ⟨v,d,t,h,e⟩ := hb n
    rw [real_read h,real_read h] at e
    exact_mod_cast e

end RotorGrid
end
#print axioms RotorGrid.auto_int
#print axioms RotorGrid.real_iff
#print axioms RotorGrid.real_read
#print axioms RotorGrid.existential_test
