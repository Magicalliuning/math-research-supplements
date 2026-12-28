import TerminalSeventy

namespace HalfRuns
namespace Phase

def base : List ℕ := [1,3,4,6,8,10]
def steps : List ℕ := [2,3,4,5,6,7,8,9,10,11]
def shrink (P : List ℕ) (q : ℕ) : List ℕ :=
  P.filter (fun x => decide ((q*x)%13 ∈ P))

def closed : ℕ → List ℕ → Bool
  | 0,P => P.isEmpty
  | n+1,P => P.isEmpty || steps.all (fun q => closed n (shrink P q))

theorem closed_step {n q : ℕ} {P : List ℕ} (h : closed (n+1) P=true)
    (hq : q ∈ steps) : closed n (shrink P q)=true := by
  have hempty (m : ℕ) : closed m []=true := by cases m <;> simp [closed]
  cases P with
  | nil => exact hempty n
  | cons a as' =>
    rw [closed,Bool.or_eq_true] at h
    rcases h with h|h
    · simp at h
    · exact List.all_eq_true.mp h q hq

/- Finite certificate on a 6-element set, checked by kernel reduction. -/
set_option maxHeartbeats 1200000 in
theorem close_four : closed 4 base=true := by decide

end Phase
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Phase.closed_step
#print axioms HalfRuns.Phase.close_four
