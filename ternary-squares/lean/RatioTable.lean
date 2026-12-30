import RatioCarry

namespace HalfRuns
namespace Factor

def box (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => box f n && f n

theorem box_at {n i : ℕ} {f : ℕ → Bool} (h : box f n=true) (hi : i<n) :
    f i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [box,Bool.and_eq_true] at h
    rcases (show i≤n by omega).eq_or_lt with he|he
    · rw [show i=n by omega]
      exact h.2
    exact ih h.1 (by omega)

def entry (d e : ℕ) : Bool :=
  if 3 ∣ d ∨ 5*d≤2*e ∨ 3*e≤5*d ∨ (81≤e ∧ e%2≠0) then true
  else hit (2*d*(d+2*e)) 16 (e^2) || decide (d=26 ∧ e=57 ∨ d=52 ∧ e=114)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem ratio_table :
    box (fun i => box (fun j => entry (2*i) (3*j)) 45) 41=true := by
  decide

attribute [local irreducible] entry hit box

theorem slope_exception {d e : ℕ} (hd : ¬3 ∣ d) (hd2 : d%2=0)
    (he : 3 ∣ e) (he1 : e<135) (he2 : e<81 ∨ e%2=0) (hl : 2*e<5*d) (hu : 5*d<3*e)
    (hh : hit (2*d*(d+2*e)) 16 (e^2)=false) :
    d=26 ∧ e=57 ∨ d=52 ∧ e=114 := by
  have ha := box_at (i:=d/2) ratio_table (by omega)
  have ht := box_at (i:=e/3) (n:=45) (f:=fun j => entry (2*(d/2)) (3*j)) ha (by omega)
  change entry (2*(d/2)) (3*(e/3))=true at ht
  rw [show 2*(d/2)=d by omega,show 3*(e/3)=e by omega] at ht
  unfold entry at ht
  rw [if_neg (by omega),hh,Bool.false_or,decide_eq_true_eq] at ht
  exact ht

end Factor
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Factor.box_at
#print axioms HalfRuns.Factor.ratio_table
#print axioms HalfRuns.Factor.slope_exception
