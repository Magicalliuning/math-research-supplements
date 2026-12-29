import CapIneq
import CoreRun
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section

def checkRow (k : ℕ) (B : Band) (r : CapRow) : Bool :=
  checkCoords k (den k) (stepP k) (cash k) radius B.lo B.hi B.purityMax
    (r.b 0) (r.b 1) (r.b 2) r.r r.u r.y
theorem checkRow_eq (k : ℕ) (B : Band) : checkRow k B = capVote k B := by
  funext r
  unfold checkRow checkCoords capVote
  rw [show three (r.b 0) (r.b 1) (r.b 2) = r.b by funext i; fin_cases i <;> rfl]

theorem all_rows {k : ℕ} {B : Band} {D : List CapRow} (h : D.all (checkRow k B)) :
    Excludes k B D := by
  rw [checkRow_eq] at h
  exact caps_ok h

end
end Wave.SOS

#print axioms Wave.SOS.all_rows
