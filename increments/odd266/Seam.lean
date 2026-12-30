import TestWindow

/-!
# A266191. Exact one-bit and carry criteria in the square range

Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
Source https://oeis.org/A266191.
For odd z < B² with B = 2^(n+1) ≥ 2, assume F((B+1)z).
Writing z=aB+b, the following are equivalent:
F(z), a+b<B, and b<B/2 together with a<B-1.
The last exceptional row really is necessary.
-/

namespace Odd266.Reflect
open OMA.S_oeis_a266191

lemma unpack {n a b : ℕ} (hb : b < 2^(n+1))
    (hf : IsFibbinary ((2^(n+1)+1) * (b + 2^(n+1)*a))) :
    IsFibbinary b ∧ IsFibbinary (b+a + 2^(n+1)*a) ∧
      (b < 2^n ∨ (b+a + 2^(n+1)*a) % 2 = 0) := by
  rw [show (2^(n+1)+1) * (b + 2^(n+1)*a) =
       b + 2^(n+1) * (b+a + 2^(n+1)*a) by ring] at hf
  exact (blocks _ hb).mp hf

/-- This necessary bit test holds even outside the square range. -/
theorem bit_needed {n a b : ℕ} (hb : b < 2^(n+1)) (ho : Odd b)
    (hf : IsFibbinary ((2^(n+1)+1) * (b + 2^(n+1)*a)))
    (hg : IsFibbinary (b + 2^(n+1)*a)) : b < 2^n := by
  have hx := (unpack hb hf).2.2
  have hy := ((blocks a hb).mp hg).2.2
  rw [pow_succ, mul_right_comm (2^n) 2 a] at hx
  have := Nat.odd_iff.mp ho
  omega

lemma carry_free {n a b : ℕ} (hb : b < 2^(n+1)) (ho : Odd b) (ha : a < 2^(n+1))
    (hf : IsFibbinary ((2^(n+1)+1) * (b + 2^(n+1)*a))) :
    IsFibbinary (b + 2^(n+1)*a) ↔ b+a < 2^(n+1) := by
  obtain ⟨hl,hh,_⟩ := unpack hb hf
  constructor
  · intro hg
    have hbit := bit_needed hb ho hf hg
    have h1 := leading _ _ hbit hl
    have h2 := leading _ _ ha ((blocks a hb).mp hg).2.1
    rw [pow_succ] at h2 ⊢
    omega
  · intro hc
    obtain ⟨_,hg,hs⟩ := (blocks a hc).mp hh
    exact (blocks _ hb).mpr ⟨hl,hg,hs.imp_left (lt_of_le_of_lt (Nat.le_add_right b a))⟩

theorem one_bit {n a b : ℕ} (hb : b < 2^(n+1)) (ho : Odd b)
    (ha : a < 2^(n+1)) (hf : IsFibbinary ((2^(n+1)+1) * (b + 2^(n+1)*a))) :
    IsFibbinary (b + 2^(n+1)*a) ↔ b < 2^n ∧ a+1 < 2^(n+1) := by
  constructor
  · intro hg
    have h := (carry_free hb ho ha hf).mp hg
    have := ho.pos
    exact ⟨bit_needed hb ho hf hg, by omega⟩
  · rintro ⟨hbit,htop⟩
    apply (carry_free hb ho ha hf).mpr
    obtain ⟨hl,hh,_⟩ := unpack hb hf
    by_contra! hc
    have hrem : b+a-2^(n+1) < 2^(n+1) := by omega
    rw [show b+a+2^(n+1)*a = (b+a-2^(n+1))+2^(n+1)*(a+1) by
      rw [mul_add,mul_one];omega] at hh
    have hhi := ((blocks _ hrem).mp hh).2.1
    have h1 := leading _ _ hbit hl
    have h2 := leading _ _ htop hhi
    rw [pow_succ] at h2 hc
    omega

/-- Version in terms of the integer z alone. -/
theorem square_test {z n : ℕ} (hz : z < (2^(n+1))^2)
    (ho : Odd z) (hf : IsFibbinary ((2^(n+1)+1)*z)) :
    IsFibbinary z ↔ z % 2^(n+1) < 2^n ∧ z + 2^(n+1) < (2^(n+1))^2 := by
  let B := 2^(n+1)
  let a := z/B
  let b := z%B
  have hp : 0 < B := by unfold B;positivity
  have hb : b < B := Nat.mod_lt _ hp
  have ha : a < B := (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [sq] at hz)
  have hbo : Odd b := Nat.odd_iff.mpr (by
    unfold b B
    rw [Nat.mod_mod_of_dvd _ (by rw [pow_succ]; exact dvd_mul_left _ _)]
    exact Nat.odd_iff.mp ho)
  have he : z = b+B*a := (Nat.mod_add_div _ _).symm
  rw [he] at hf
  have htest := one_bit hb hbo ha hf
  rw [← he] at htest
  rw [htest]
  change b < 2^n ∧ a+1 < B ↔ b < 2^n ∧ z+B < B^2
  apply and_congr_right
  intro _
  rw [sq]
  constructor
  · intro h
    have := Nat.mul_le_mul_left B (show a+2 ≤ B by omega)
    rw [mul_add] at this
    omega
  · intro h
    by_contra! he'
    have := Nat.mul_le_mul_left B he'
    rw [mul_add,mul_one] at this
    omega

theorem square_prefix {m n u e : ℕ} (hu : Odd u)
    (hw : a (m+4) = 2^e * proxy n u)
    (ht : u * pair m + 2^(n+1) < (2^(n+1))^2)
    (hb : u * pair m % 2^(n+1) < 2^n) :
    ∀ j : ℕ, j ≤ e+(n+1) → 2^j*u ∈ terms m := by
  have hp : Odd (pair m) := by
    have hpos := Nat.mul_pos (OMA.R_oeis_a266191_R2.a_pos (n := m+2) (by omega))
      (OMA.R_oeis_a266191_R2.a_pos (n := m+3) (by omega))
    apply Nat.odd_iff.mpr
    unfold pair
    have := Nat.not_dvd_divMaxPow (by decide : 1 < 2) hpos.ne'
    omega
  have hz := (strip_pair m _).mp (winner_test (w := proxy n u) ⟨e,hw⟩)
  rw [proxy,mul_assoc] at hz
  have hs : u * pair m < (2^(n+1))^2 := (Nat.le_add_right _ _).trans_lt ht
  have hf := (square_test hs (hu.mul hp) hz).mpr ⟨hb,ht⟩
  have hsize : u * pair m ≤ 2^(0+1)*(2^(n+1))^2 := hs.le.trans (Nat.le_mul_of_pos_left _ (by decide))
  exact window_prefix hu.pos hw hsize ((window hsize hz).mp hf)

end Odd266.Reflect
