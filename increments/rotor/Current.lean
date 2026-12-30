import Tape

/-!
# Current through a finite set of first-row sites
Liuning Peng (Magicalliuning) with OpenAI Codex, GPT-6.
The clock, sent counts and stack balance are from @kamn, PR 188176.
-/
noncomputable section
namespace RotorTape
open OMA.S_oeis_a402155 RotorDepartures RotorOdometer RotorStacks Finset

def east (n : ℕ) (x : ℤ) : ℤ :=
  (sent (stopTime n) (x,1) 1 : ℤ) - sent (stopTime n) (x+1,1) 3

def up (n : ℕ) (x : ℤ) : ℤ :=
  (sent (stopTime n) (x,1) 2 : ℤ) - sent (stopTime n) (x,2) 0

def drift (n : ℕ) (x : ℤ) := east n x - east n (x-1) + up n x

/-- Net outward current through all edges other than the absorbing ones.
Internal horizontal edges occur with both signs. -/
def rim (A : Finset ℤ) (n : ℕ) : ℤ := ∑ x ∈ A, drift n x
def flux (A : Finset ℤ) (a b : ℕ) := rim A b - rim A a
def hits (a b : ℕ) (x : ℤ) : ℤ := (c b x:ℤ) - c a x
def phase (n : ℕ) (p : Pt) := (st (stopTime n)).rot p

lemma phase_law (n : ℕ) (p : Pt) (hp : p.2 ≠ 0) :
    phase n p = odometer n p % 4 := phase_eq _ p hp

theorem drift_formula (n : ℕ) (x : ℤ) :
    drift n x + c n x = if x = 0 then (n:ℤ) else 0 := by
  have h := completed n x 1 le_rfl
  have g := count_eq n x
  simp only [odometer,incoming,sent,exits,Prod.mk.injEq,and_true,
    bottomDepartures,show (1:ℤ)+1 = 2 by decide,sub_self,ite_true,ite_false,
    Int.one_ne_zero] at h g
  simp only [drift,east,up,sent,exits,sub_add_cancel,Int.one_ne_zero,ite_false]
  by_cases e : x=0
  · rw [if_pos e]; rw [if_pos e.symm] at h;omega
  · rw [if_neg e]; rw [if_neg (Ne.symm e)] at h;omega

theorem rim_formula (A : Finset ℤ) (n : ℕ) :
    rim A n + (∑ x ∈ A, (c n x:ℤ)) = if 0 ∈ A then (n:ℤ) else 0 := by
  rw [rim,← sum_add_distrib]
  simp only [drift_formula,sum_ite_eq']

theorem flux_formula (A : Finset ℤ) (a b : ℕ) :
    flux A a b + (∑ x ∈ A, hits a b x) = if 0 ∈ A then (b:ℤ)-a else 0 := by
  have ha := rim_formula A a
  have hb := rim_formula A b
  unfold flux hits
  rw [sum_sub_distrib]
  split_ifs at * <;> omega

def turnsAt (a b : ℕ) (p : Pt) : ℤ := ((odometer b p:ℤ)-odometer a p)/4

/-- The phase at both endpoints is essential. A full number of turns
at the first-row site gives exactly that many landings below it. -/
theorem turns_hits (a b : ℕ) (x : ℤ) (h : phase a (x,1) = phase b (x,1)) :
    turnsAt a b (x,1) = hits a b x := by
  rw [phase_law _ _ (by decide : (1:ℤ)≠0),phase_law _ _ (by decide : (1:ℤ)≠0)] at h
  simp only [turnsAt,hits,count_eq,odometer,bottomDepartures] at *
  omega

def edgeView (a b : ℕ) := (b-a,phase a s,phase a e,phase b s,phase b e)
def central : Finset ℤ := {0,1}

theorem central_flux (a b : ℕ) :
    flux central a b = (b:ℤ) - a - hits a b 0 - hits a b 1 := by
  have h := flux_formula central a b
  rw [if_pos (by simp [central]),show ∑ x ∈ central, hits a b x = hits a b 0 + hits a b 1 by simp [central]] at h
  omega

lemma observed :
    edgeView 13 20 = (7,1,1,1,1) ∧ edgeView 20 27 = (7,1,1,1,1) ∧
    hits 13 20 0 = 3 ∧ hits 20 27 0 = 2 ∧ hits 13 20 1 = 1 ∧ hits 20 27 1 = 1 := by
  have ps (n : ℕ) := phase_law n s (by decide)
  have pe (n : ℕ) := phase_law n e (by decide)
  have cs (n : ℕ) : c n 0 = (odometer n s + 3)/4 := count_eq n 0
  have ce (n : ℕ) : c n 1 = (odometer n e + 3)/4 := count_eq n 1
  simp only [edgeView,hits,ps,pe,cs,ce,values13.1,values13.2,
    values20.1,values20.2,values27.1,values27.2]
  decide

theorem collision :
    edgeView 13 20 = edgeView 20 27 ∧
    turnsAt 13 20 s = 3 ∧ turnsAt 20 27 s = 2 ∧
    flux central 13 20 = 3 ∧ flux central 20 27 = 4 ∧
    2*(hits 13 20 0 + hits 13 20 1) - 7 = 1 ∧
    2*(hits 20 27 0 + hits 20 27 1) - 7 = -1 := by
  obtain ⟨a,b,d,f,g,h⟩ := observed
  rw [a,b,central_flux,central_flux,d,f,g,h]
  simp only [turnsAt,values13.1,values20.1,values27.1]
  decide

theorem no_phase_recovery :
    ¬ ∃ f : (ℕ × ℕ × ℕ × ℕ × ℕ) → ℤ, ∀ n, f (edgeView n (n+7)) = flux central n (n+7) := by
  rintro ⟨f,h⟩
  have x : f (edgeView 13 20) = 3 := (h 13).trans collision.2.2.2.1
  have y : f (edgeView 20 27) = 4 := (h 20).trans collision.2.2.2.2.1
  rw [collision.1] at x
  omega

end RotorTape
end
#print axioms RotorTape.drift_formula
#print axioms RotorTape.flux_formula
#print axioms RotorTape.collision
#print axioms RotorTape.no_phase_recovery
