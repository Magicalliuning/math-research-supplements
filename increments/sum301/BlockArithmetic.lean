import Mathlib.Tactic
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Terminal blocks and divisibility
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/

namespace Sum301.Ends

theorem shift_identity {b : ℕ} (hb : 1 < b) (r x : ℕ) :
    (b-1)*(r+b*x)+r = b*((b-1)*x+r) := by
  obtain ⟨c,hc⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  rw [hc,Nat.succ_eq_add_one,Nat.add_sub_cancel]
  ring

theorem terminal {b r x : ℕ} (hb : 1 < b) (hr : r < b)
    (h : b ∣ (b-1)*x+r) : x%b = r := by
  have eq : x + ((b-1)*x+r) = r + b*x := by
    have : (b-1)*x + x = b*x := by rw [←Nat.succ_mul,show (b-1).succ=b by omega]
    omega
  have he := congrArg (fun n : ℕ => n%b) eq
  rw [Nat.add_mod x, Nat.mod_eq_zero_of_dvd h,Nat.add_zero,Nat.mod_mod,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr] at he
  exact he

/-- The first digit of r is nonzero at the full block width. Thus
divisibility by j+1 blocks forces at least j+1 blocks of digits. -/
theorem many_places {b r x : ℕ} (hb : 1 < b) (hr : r < b) (j : ℕ)
    (h : b^(j+1) ∣ (b-1)*x+r) : b^j * r ≤ x := by
  induction j generalizing x with
  | zero =>
    rw [pow_zero,one_mul]
    rw [pow_one] at h
    exact (terminal hb hr h) ▸ Nat.mod_le x b
  | succ j ih =>
    have hm : x%b = r := terminal hb hr
      ((dvd_pow_self b (by omega : j+1+1 ≠ 0)).trans h)
    have eq : r + b*(x/b) = x := hm ▸ Nat.mod_add_div x b
    have step : b^(j+1) ∣ (b-1)*(x/b)+r := by
      apply Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < b)
      rw [←pow_succ', ←shift_identity hb,eq]
      exact h
    rw [pow_succ', Nat.mul_assoc]
    exact (Nat.mul_le_mul_left b (ih step)).trans (Nat.mul_div_le x b)

theorem width_divides {b r t x j : ℕ} (hb : b=10^(t+1))
    (hr : 10^t ≤ r) (hl : r < b) (h : b^j ∣ (b-1)*x+r) :
    b^j ∣ 10^(Nat.digits 10 x).length := by
  cases j with
  | zero => simp
  | succ j =>
    have base : 1 < b := by rw [hb];exact Nat.one_lt_pow (by omega) (by decide)
    have high := (Nat.mul_le_mul_left (b^j) hr).trans (many_places base hl j h)
    rw [hb,←pow_mul,←pow_add] at high
    have len := (Nat.lt_digits_length_iff (by decide : 1 < 10) x).mpr high
    rw [hb,←pow_mul]
    apply Nat.pow_dvd_pow
    rw [Nat.mul_succ]
    omega

/-- The last incomplete word is bounded. At sufficient precision,
the two congruences at a sum cut therefore force an exact identity. -/
theorem splice {M c r A B p f : ℕ} (eq : A = p + f*B)
    (ha : M ∣ c*A+2*r) (hb : M ∣ c*B+r)
    (hs : c*p+2*r < M) (hf : f*r < M) :
    c*A+2*r = f*(c*B+r) := by
  have e : c*p+2*r + f*(c*B+r) = f*r + (c*A+2*r) := by rw [eq];ring
  have he := congrArg (fun x : ℕ => x%M) e
  have hfb := dvd_mul_of_dvd_right hb f
  rw [Nat.add_mod (c*p+2*r),Nat.mod_eq_zero_of_dvd hfb,Nat.add_zero,Nat.mod_mod,
    Nat.mod_eq_of_lt hs,Nat.add_mod (f*r),Nat.mod_eq_zero_of_dvd ha,Nat.add_zero,
    Nat.mod_mod,Nat.mod_eq_of_lt hf] at he
  omega

end Sum301.Ends
