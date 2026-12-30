import FactorCore

namespace HalfRuns
namespace Tune

theorem cube_step {A q : ℕ} (hq : 3 ∣ q) (ha : A ≡ 1+q [MOD 3*q]) :
    A^3 ≡ 1+3*q [MOD 3*(3*q)] := by
  obtain ⟨u,hu⟩ := hq
  have hA : (A:ℤ) ≡ 1+(q:ℤ) [ZMOD 3*q] := by
    rw [Nat.modEq_iff_dvd] at ha
    apply Int.modEq_iff_dvd.mpr
    push_cast at ha
    exact ha
  obtain ⟨z,hz⟩ := hA.dvd
  have h1 : (A:ℤ)=1+q*(1-3*z) := by linarith only [hz]
  rw [Nat.modEq_iff_dvd]
  push_cast
  refine ⟨z-(u:ℤ)*(1-3*z)^2-(u:ℤ)^2*(1-3*z)^3,?_⟩
  rw [h1,hu]
  push_cast
  ring

theorem eleven_step (k : ℕ) :
    (11:ℕ)^(2*3^k) ≡ 1+3^(k+1) [MOD 3*3^(k+1)] := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ 3 k,mul_assoc 2 (3^k) 3 |>.symm,pow_mul,
      pow_succ' 3 (k+1)]
    exact cube_step (dvd_pow_self _ (by omega)) ih

theorem linear_power {u q : ℕ} (hu : u ≡ 1+q [MOD 3*q]) (hq : 3 ∣ q) (d : ℕ) :
    u^d ≡ 1+q*d [MOD 3*q] := by
  induction d with
  | zero => simp; rfl
  | succ d ih =>
    rw [pow_succ]
    apply (ih.mul hu).trans
    have h1 : 3*q ∣ q*(q*d) := by
      rw [mul_comm 3 q]
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_left hq _)
    have he : (1+q*d)*(1+q)=(1+q*(d+1))+q*(q*d) := by ring
    rw [he]
    have h2 : q*(q*d) ≡ 0 [MOD 3*q] := Nat.modEq_zero_iff_dvd.mpr h1
    simpa only [add_zero] using h2.add_left (1+q*(d+1))

theorem choose_offset {a b q : ℕ} (h : a ≡ b [MOD q]) :
    ∃ d : ℕ, a+q*d ≡ b [MOD 3*q] := by
  refine ⟨b/q+2*(a/q),?_⟩
  have he : a+q*(b/q+2*(a/q))=b+(3*q)*(a/q) := by
    have h1 := Nat.mod_add_div a q
    rw [show a%q=b%q from h] at h1
    linear_combination h1.symm + Nat.mod_add_div b q
  rw [he]
  exact Nat.modEq_iff_dvd.mpr ⟨-((a/q:ℕ):ℤ),by rw [Nat.cast_add,Nat.cast_mul (3*q)]; ring⟩

/-- The local equation for D=5^a (H-1)/(4*11^b). -/
def Target (A J z q : ℕ) : Prop := A^2+8*J^2 ≡ 8*A*J*z [MOD q]

theorem target_lift {A J z q r d : ℕ} (hz : 3 ∣ z) (hJ : J^2%3=1)
    (hq : 3 ∣ q) (hr : r ≡ 1+q*d [MOD 3*q])
    (he : A^2+8*J^2+q*d ≡ 8*A*J*z [MOD 3*q]) : Target A (J*r) z (3*q) := by
  have h1 : 16*J^2 ≡ 1 [MOD 3] := by
    change 16*J^2%3=1%3
    rw [Nat.mul_mod,hJ]
  have h2 : (16*J^2)*(q*d) ≡ q*d [MOD 3*q] := by
    rw [Nat.modEq_iff_dvd] at h1 ⊢
    obtain ⟨c,hc⟩ := h1
    refine ⟨c*d,?_⟩
    rw [Nat.cast_mul (16*J^2),Nat.cast_mul q,Nat.cast_mul 3 q]
    linear_combination (q:ℤ)*d*hc
  have h3 : 8*J^2*(q^2*d^2) ≡ 0 [MOD 3*q] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    have h4 : 3*q ∣ q^2 := by rw [pow_two]; exact mul_dvd_mul_right hq _
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h4 _) _
  have h5 : 8*A*J*(z*d*q) ≡ 0 [MOD 3*q] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right
      (mul_dvd_mul_right (dvd_mul_of_dvd_left hz _) q) _)
  have h6 := ((hr.mul_left J).pow 2).mul_left 8
  have h7 := ((hr.mul_left J).mul_left (8*A)).mul_right z
  unfold Target
  apply (h6.add_left (A^2)).trans
  apply Nat.ModEq.trans _ h7.symm
  rw [show A^2+8*(J*(1+q*d))^2=A^2+8*J^2+(16*J^2*(q*d)+8*J^2*(q^2*d^2)) by ring,
    show 8*A*(J*(1+q*d))*z=8*A*J*z+8*A*J*(z*d*q) by ring]
  have h8 := ((h2.add h3).add_left (A^2+8*J^2))
  rw [add_zero] at h8
  have h9 := h5.add_left (8*A*J*z)
  rw [add_zero] at h9
  exact h8.trans (he.trans h9.symm)

end Tune
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Tune.cube_step
#print axioms HalfRuns.Tune.eleven_step
#print axioms HalfRuns.Tune.linear_power
#print axioms HalfRuns.Tune.choose_offset
#print axioms HalfRuns.Tune.target_lift
