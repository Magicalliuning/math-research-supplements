import PhaseFilter

namespace HalfRuns
namespace Phase
open Terminal Cross Cyclic

def sign (e : ℕ) := if e%3=1 then 1 else 12

theorem phase_low {u d e : ℕ} (h : u%6=3) (he : d*e=u) (h3 : ¬3 ∣ e) :
    d%6=3 := by
  have h1 : 3 ∣ d*e := by rw [he];omega
  have h2 : 3 ∣ d := ((by decide : Nat.Prime 3).dvd_mul.mp h1).resolve_right h3
  have h4 : ¬2 ∣ d := by
    intro h0
    have := dvd_mul_of_dvd_left h0 e
    rw [he] at this
    omega
  omega

theorem power {T e : ℕ} (ht : 1≤T) : T^e ≡ T^(e%3) [MOD phi T] := by
  have h1 : T^3=1+phi T*(T-1) := by
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le ht
    rw [hz,Nat.add_sub_cancel_left,phi]
    ring
  have h2 : T^3 ≡ 1 [MOD phi T] := by rw [h1];exact Nat.add_mul_mod_self_left _ _ _
  have h := (h2.pow (e/3)).mul_left (T^(e%3))
  rw [← pow_mul,← pow_add,Nat.mod_add_div,one_pow,mul_one] at h
  exact h

theorem inherited {u y d e : ℕ} (hu : u%6=3) (hn : ¬13 ∣ u)
    (hy : y^2 ≡ 10+3*3^u [MOD phi (3^u)])
    (he : d*e=u) (h3 : ¬3 ∣ e) : OK (sign e*d) := by
  have hd := phase_low hu he h3
  have hd' : ¬13 ∣ d := fun h => hn (he ▸ dvd_mul_of_dvd_left h e)
  let T := (3:ℕ)^d
  have ht : 1≤T := by unfold T;exact Nat.succ_le_of_lt (by positivity)
  have hs : 3^u ≡ T^(e%3) [MOD phi T] := by rw [← he,pow_mul];exact power ht
  have hf : phi (3^u) ≡ phi (T^(e%3)) [MOD phi T] := ((hs.pow 2).add hs).add_right 1
  have hg : phi T ∣ phi (3^u) := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply hf.trans
    apply Nat.modEq_zero_iff_dvd.mpr
    rcases (show e%3=1 ∨ e%3=2 by omega) with h|h
    · rw [h,pow_one]
    · rw [h]
      refine ⟨T*(T-1)+1,?_⟩
      obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le ht
      rw [hz,Nat.add_sub_cancel_left,phi,phi]
      ring
  have h1 := (hy.of_dvd hg).trans ((hs.mul_left 3).add_left 10)
  rcases (show e%3=1 ∨ e%3=2 by omega) with h|h
  · rw [h,pow_one] at h1
    rw [sign,if_pos h,one_mul]
    exact positive hd hd' h1
  · rw [h] at h1
    rw [sign,if_neg (by omega)]
    exact negative hd hd' h1

theorem divisor {t u x y s r : ℕ} (hw : SFAWindow (3*u+1) x y) (ht : 3≤t)
    (hh : t<u) (hr : u<2*t) (hx : x^2%27=9) (hm : MirrorDigits (3*u+1) (x^2))
    (hs : Small t (x^2) s) (hg : Small u (x^2) r) :
    ∀ d e : ℕ, d*e=u → ¬3 ∣ e → OK (sign e*d) := by
  obtain ⟨h0,_,_,hc,_⟩ := double hw ht hh hr hx hm hs hg
  have hd := no_39 (pair hw ht hh hr hx hm hs hg) hc
  obtain ⟨_,b,f⟩ := end_shape hw (by omega) hx hm hg
  have hb : b=1 := by
    obtain ⟨A,B,C,ha,hb,_,_,hj⟩ := f.shape
    have g := (overlapping ht hh hr hx hm hs hg).2.1
    have hz := Inverse.fixed (by omega : 3≤u) hx hm (sign_le hg) g
    dsimp only at hz
    omega
  subst b
  rcases f.residue with ⟨h,_⟩|⟨_,h⟩
  · omega
  have h1 := (ysq hw).trans (h.add_right 1)
  rw [show 9+3*3^u+1=10+3*3^u by omega] at h1
  intro d e he h3
  exact inherited h0 (by omega) h1 he h3

end Phase
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Phase.phase_low
#print axioms HalfRuns.Phase.power
#print axioms HalfRuns.Phase.inherited
#print axioms HalfRuns.Phase.divisor
