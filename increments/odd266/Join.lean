import Reflect

/-!
# Fibbinary test after a bounded change

Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
If s+c is fibbinary and 0 ≤ c ≤ T for a power of two T, testing
s modulo 4T suffices. The two extra bits detect a propagated carry.
-/

namespace Odd266.Reflect
open OMA.S_oeis_a266191

lemma split_at (x k : ℕ) :
    IsFibbinary x ↔ IsFibbinary (x % 2^(k+1)) ∧ IsFibbinary (x / 2^(k+1)) ∧
      (x % 2^(k+1) < 2^k ∨ x / 2^(k+1) % 2 = 0) := by
  have h := blocks (x/2^(k+1)) (Nat.mod_lt x (show 0 < 2^(k+1) by positivity))
  rwa [Nat.mod_add_div] at h

lemma truncate (x k : ℕ) (hf : IsFibbinary x) : IsFibbinary (x % 2^k) := by
  cases k with
  | zero => rw [pow_zero,Nat.mod_one]; unfold IsFibbinary; decide
  | succ k => exact ((split_at x k).mp hf).1

lemma no_three {x : ℕ} (hf : IsFibbinary x) : x%4 ≠ 3 := by
  intro h
  have hb : IsFibbinary (x%4) := truncate x 2 hf
  rw [h] at hb
  exact (by unfold IsFibbinary at hb; revert hb; decide)

lemma small_four {x : ℕ} (hx : x < 4) (h : x ≠ 3) : IsFibbinary x := by
  interval_cases x <;> first | (unfold IsFibbinary; decide) | omega

lemma predecessor {q : ℕ} (h : IsFibbinary (q+1)) (hne : q%4 ≠ 3) :
    IsFibbinary q := by
  have hg := (split_at (q+1) 1).mp h
  rw [split_at q 1]
  norm_num at hg ⊢
  refine ⟨small_four (by omega) hne,?_,?_⟩
  · rw [show q/4 = (q+1)/4 by omega]
    exact hg.2.1
  · omega

lemma add_quiet {s c r : ℕ} (hc : c ≤ 2^(r+1)) (hf : IsFibbinary (s+c)) :
    IsFibbinary s ↔ IsFibbinary (s % (4 * 2^(r+1))) := by
  let T := 2^(r+1)
  let q := s / T
  let b := s % T
  have ht : 0 < T := by unfold T; positivity
  have hb : b < T := Nat.mod_lt _ ht
  have hs : s = b + T*q := (Nat.mod_add_div _ _).symm
  have hmod : s % (4*T) = b + T * (q%4) := by
    have he : s = b + T * (q%4) + (4*T)*(q/4) := by
      calc
        s = b + T*q := hs
        _ = b + T*(q%4+4*(q/4)) := by rw [Nat.mod_add_div q 4]
        _ = _ := by ring
    have hlt : b + T*(q%4) < 4*T := by
      have := Nat.mul_le_mul_left T (show q%4 ≤ 3 by omega)
      omega
    rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt]
  constructor
  · intro h
    rw [show 4 * 2^(r+1) = 2^(2+(r+1)) by rw [pow_add 2 2 (r+1)]; rfl]
    exact truncate _ _ h
  intro h
  change IsFibbinary (s % (4*T)) at h
  rw [hmod] at h
  obtain ⟨hl,hq,hsafe⟩ := (blocks (q%4) hb).mp h
  have hne : q%4 ≠ 3 := by have := no_three hq;omega
  have hq' : IsFibbinary q := by
    change c ≤ T at hc
    rw [show s+c = b+c+T*q by rw [hs];ring] at hf
    by_cases he : b+c < T
    · exact ((blocks q he).mp hf).2.1
    have he' : b+c-T < T := by omega
    rw [show b+c+T*q = (b+c-T)+T*(q+1) by rw [mul_add,mul_one];omega] at hf
    exact predecessor ((blocks (q+1) he').mp hf).2.1 hne
  rw [hs]
  exact (blocks _ hb).mpr ⟨hl,hq',by omega⟩

lemma low_bit (s d : ℕ) (hd : d < 2) :
    IsFibbinary (d + 2*s) ↔ IsFibbinary s ∧ (d = 0 ∨ s%2 = 0) := by
  have hh : IsFibbinary d := small_four (by omega) (by omega)
  rw [show d + 2*s = d + 2^(0+1)*s by rfl,blocks s (by simpa using hd)]
  simp [hh]

/-- For B = 2^(n+1) and T = 2^(r+1), the only bits to inspect
are those in positions n through n+r+3 of z. -/
theorem window {n r z : ℕ} (hsize : z ≤ 2^(r+1) * (2^(n+1))^2)
    (hf : IsFibbinary ((2^(n+1)+1)*z)) :
    IsFibbinary z ↔ IsFibbinary ((z / 2^n) % (8 * 2^(r+1))) := by
  let D := 2^n
  let B := 2^(n+1)
  let T := 2^(r+1)
  let b := z % B
  let s := z / B
  have hd : 0 < D := by unfold D;positivity
  have hb' : B = D*2 := pow_succ 2 n
  have hb : b < B := Nat.mod_lt _ (by unfold B; positivity)
  have he : z = b+B*s := (Nat.mod_add_div _ _).symm
  change IsFibbinary ((B+1)*z) at hf
  rw [show (B+1)*z = b+B*(b+s+B*s) by rw [he];ring] at hf
  obtain ⟨hf1,hf2,_⟩ := (blocks _ hb).mp hf
  let carry := (b+s)/B
  have hp : 0 < B := by omega
  have hcar : carry ≤ T := by
    have hs : s ≤ T*B := by
      apply Nat.le_of_mul_le_mul_left _ hp
      have hsq : T*B^2 = B*(T*B) := by ring
      change z ≤ T*B^2 at hsize
      rw [hsq] at hsize
      exact (Nat.mul_div_le _ _).trans hsize
    have hdiv : b+s < (T+1)*B := by rw [add_mul,one_mul];omega
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr hdiv)
  have hh : IsFibbinary (s+carry) := by
    have h := ((split_at (b+s+B*s) n).mp hf2).2.1
    change IsFibbinary ((b+s+B*s)/B) at h
    rw [Nat.add_mul_div_left _ _ hp,add_comm] at h
    exact h
  have hs := add_quiet (r := r) hcar hh
  let d := b / D
  have hdl : d < 2 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
  have hdz : d = 0 ↔ b < D := Nat.div_eq_zero_iff_lt hd
  have hlo : z/D = d + 2*s := by
    rw [he,hb',mul_assoc,Nat.add_mul_div_left _ _ hd]
  have hmod : (d+2*s)%(8*T) = d+2*(s%(4*T)) := by
    have heq : d+2*s = d+2*(s%(4*T)) + 8*T*(s/(4*T)) := by
      calc
        _ = d+2*(s%(4*T)+4*T*(s/(4*T))) := by rw [Nat.mod_add_div]
        _ = _ := by ring
    have hl := Nat.mod_lt s (show 0 < 4*T by unfold T; positivity)
    rw [heq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  change IsFibbinary z ↔ IsFibbinary ((z/D)%(8*T))
  rw [hlo,hmod,low_bit _ _ hdl,he,blocks _ hb]
  have hpar : s%(4*T)%2 = s%2 := Nat.mod_mod_of_dvd _ (by exact ⟨2*T,by ring⟩)
  rw [hpar,hdz,hs]
  exact and_iff_right hf1

end Odd266.Reflect
