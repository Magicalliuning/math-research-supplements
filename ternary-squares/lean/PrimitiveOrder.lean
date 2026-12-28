import WordBridge
import LiftEnds

namespace HalfRuns
namespace Words
open Grow

/-- The numerical no-repetition condition makes sense for arbitrary
digits. In particular we can check it before locating the first 2. -/
theorem primitive_of_unique {L X : ℕ} (hs : UniqueSums L X) :
    PrimitiveCode L X := by
  intro p n hp hl hn he
  have hn' : n<L := by
    have h2 := Nat.mul_le_mul_right n hp.two_le
    omega
  have hh : 0<L := by omega
  have hm : 3^L ≡ 1 [MOD 3^L-1] := by
    apply Nat.modEq_iff_dvd.mpr
    have h : 1≤3^L := Nat.succ_le_of_lt (by positivity)
    refine ⟨-1,?_⟩
    rw [Nat.cast_sub h]
    ring
  have hv : 3^n*X ≡ X [MOD 3^L-1] := by
    apply Nat.ModEq.add_right_cancel' (X%3^n)
    rw [he]
    simpa using (hm.mul_right (X%3^n)).add_left X
  have hv' : X*(3^n+3^0) ≡ X*(3^0+3^0) [MOD 3^L-1] := by
    rw [mul_add,mul_add,mul_comm X (3^n),pow_zero,mul_one]
    exact hv.add_right X
  have hu := hs n 0 0 0 hn' hh hh hh hv'
  omega

end Words

theorem Grow.Strong.primitive {h x y : ℕ} (g : Grow.Strong h x y) :
    Words.PrimitiveCode (210*h) (x^2) :=
  Words.primitive_of_unique g.sums
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Words.primitive_of_unique
#print axioms HalfRuns.Grow.Strong.primitive
