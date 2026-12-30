import FactorRead
import CoupledBlocks

namespace HalfRuns
namespace Factor

/-- Given 3^k | a X + b and a = 2 mod 3, this reads the next k trits of X.
False means the indicated precision has no witness. -/
def hit (a : ℕ) : ℕ → ℕ → Bool
  | 0,_ => false
  | k+1,b => if b%3=2 then true else hit a k ((a*(b%3)+b)/3)

theorem hit_false {k a b X : ℕ} (ha : a%3=2) (he : 3^k ∣ a*X+b)
    (hm : MirrorDigits k X) : hit a k b=false := by
  induction k generalizing b X with
  | zero => rfl
  | succ k ih =>
    have h1 : 3 ∣ a*X+b := (dvd_pow_self 3 (by omega : k+1≠0)).trans he
    have hu : a*X ≡ 2*X [MOD 3] := (show a ≡ 2 [MOD 3] from ha).mul_right X
    change (a*X)%3=(2*X)%3 at hu
    have hd : X%3=b%3 := by omega
    have h2 := mirror_iff.mp hm 0 (by omega)
    rw [pow_zero,Nat.div_one] at h2
    rw [hit,if_neg (by omega : b%3≠2)]
    apply ih (X:=X/3)
    · have hh : a*X+b=(a*(b%3)+b)+3*(a*(X/3)) := by
        rw [← hd]
        linear_combination a*(Nat.mod_add_div X 3).symm
      obtain ⟨z,hz⟩ := he
      rw [hh,pow_succ'] at hz
      have ht := congrArg (fun n : ℕ => n/3) hz
      rw [Nat.add_mul_div_left _ _ (by decide),mul_assoc 3,
        Nat.mul_div_cancel_left _ (by decide),add_comm] at ht
      exact ⟨z,ht⟩
    · exact Coupled.suffix (s:=1) (r:=k) (by rw [add_comm]; exact hm)

theorem ratio_mod {d e V z N M : ℕ}
    (hw : 2*V^2+1+4*V*z=N)
    (hm : M ∣ N) (h : 2*e*V ≡ 2*d*z [MOD M]) :
    M ∣ 2*d*(d+2*e)*z^2+e^2 := by
  let C := e*V+d*z+2*e*z
  have h1 : 2*e*V*C + (2*d*(d+2*e)*z^2+e^2)=2*d*z*C + e^2*N := by
    dsimp [C]
    rw [← hw]
    ring
  have hh := ((h.mul_right C).add_right (2*d*(d+2*e)*z^2+e^2)).symm
  rw [h1] at hh
  have hv : 2*d*(d+2*e)*z^2+e^2 ≡ e^2*N [MOD M] := by
    rw [Nat.modEq_iff_dvd] at hh ⊢
    rw [Nat.cast_add,Nat.cast_add (2*d*z*C),add_sub_add_left_eq_sub] at hh
    exact hh
  exact Nat.modEq_zero_iff_dvd.mp (hv.trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hm _)))

theorem ratio_no_hit {d e L x y k : ℕ} (hw : SFAWindow L x y) (hk : k≤L)
    (h : 2*e*(y-x) ≡ 2*d*x [MOD 3^k]) (hd : ¬3 ∣ d) (he : 3 ∣ e)
    (hm : MirrorDigits k (x^2)) : hit (2*d*(d+2*e)) k (e^2)=false := by
  have hh : (2*d*(d+2*e))%3=2 := by
    have h1 : d%3=1 ∨ d%3=2 := by omega
    have h2 : (d+2*e)%3=d%3 := by omega
    rw [Nat.mul_mod,h2,Nat.mul_mod 2 d]
    rcases h1 with hp|hp <;> rw [hp]
  exact hit_false hh (ratio_mod (window_identity hw) (pow_dvd_pow 3 hk) h) hm

end Factor
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Factor.hit_false
#print axioms HalfRuns.Factor.ratio_mod
#print axioms HalfRuns.Factor.ratio_no_hit
