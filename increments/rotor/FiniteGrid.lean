import LinearGrid
import CapTable

/-!
Exact integer linear description in a triangle of area O(n). There is
no guess about which cells the walk has visited. A solution always exists
and all solutions have the same entire bottom readout.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorGrid
open Finset RotorCycles RotorCone OMA.S_oeis_a402155
open RotorDual (Pt)

abbrev Feasible (n : ℕ) := System n (allowed n)

def bottom (v d : ZTable) (m : ℤ) := v (m,1) + d (m,1)

variable {n : ℕ} {v d t z : ZTable}

theorem finite_allowed (n : ℕ) :
    ∃ S : Finset Pt, ∀ p, allowed n p → p ∈ S := by
  let r := (radius n:ℤ)
  refine ⟨Icc (-r) r ×ˢ Icc 1 (2*r+1),fun p h => ?_⟩
  simp only [mem_product,mem_Icc,r]
  unfold allowed at h
  omega

theorem pack (hz : Balanced n z) : Feasible n (N z) (D z) (T z) := by
  refine encode hz (fun p => ?_) ?_
  · have a := bounds hz p
    omega
  · intro p no
    by_contra ne
    exact no (in_cone hz p ne)

theorem unpacked (h : Feasible n v d t) : Balanced n (recover v d t) :=
  decode h (finite_allowed _) (fun _ hp => hp.1)

theorem readout_all (h : Feasible n v d t) (m : ℤ) : bottom v d m = (c n m:ℤ) :=
  read h (finite_allowed _) (fun _ hp => hp.1) m

theorem solvable (n : ℕ) : ∃ v d t, Feasible n v d t :=
  ⟨_,_,_,pack (actual n)⟩

theorem all_profiles (n : ℕ) (w : ℤ → ℤ) :
    (∀ m, w m = (c n m:ℤ)) ↔ ∃ v d t, Feasible n v d t ∧ w = bottom v d := by
  constructor
  · intro h
    obtain ⟨v,d,t,e⟩ := solvable n
    exact ⟨v,d,t,e,funext fun m => (h m).trans (readout_all e m).symm⟩
  · rintro ⟨v,d,t,e,rfl⟩
    exact readout_all e

theorem array_grid {H : ℕ} {a : ZTable} (h : Decode n H a) :
    ∃ v d t, Feasible n v d t ∧ ∀ m : ℤ, exitValue H a m = bottom v d m := by
  have b := pack (decode_balanced h)
  exact ⟨_,_,_,b,fun m => (RotorCycles.readout h m).trans (readout_all b m).symm⟩

theorem pair_equivalence :
    (∃ B : ℤ, ∀ n : ℕ, |2*((c n 0:ℤ)+c n 1)-n| ≤ B) ↔
    (∃ B : ℤ, ∀ (n : ℕ) (v d t : ZTable), Feasible n v d t →
       |2*(bottom v d 0+bottom v d 1)-n| ≤ B) := by
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨B,fun n v d t h => ?_⟩
    rw [readout_all h,readout_all h]
    exact hB n
  · rintro ⟨B,hB⟩
    refine ⟨B,fun n => ?_⟩
    obtain ⟨v,d,t,e⟩ := solvable n
    simpa only [readout_all e] using hB n v d t e

/-- The constraints are local. Even the east variables are only 0, 1 or 2. -/
theorem variable_ranges (h : Feasible n v d t) (p : Pt) :
    0 ≤ v p ∧ v p ≤ (n:ℤ) ∧ (d p=0 ∨ d p=1) ∧ (t p=0 ∨ t p=1 ∨ t p=2) := by
  have a := h.1 p
  have b := h.1 (right p)
  omega

end RotorGrid
end
#print axioms RotorGrid.solvable
#print axioms RotorGrid.unpacked
#print axioms RotorGrid.readout_all
#print axioms RotorGrid.all_profiles
#print axioms RotorGrid.pair_equivalence
