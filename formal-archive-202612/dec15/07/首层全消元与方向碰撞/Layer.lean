import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Lemmas

namespace Layer

theorem three {K : Type*} [CommRing K] (x z a b c : K) :
    (1-x^2)*a+x^2*b-2*x*z*(b-c)+2*z*(b-c)-b =
    (1-x)*((1+x)*(a-b)+2*z*(b-c)) := by ring

theorem recover {K : Type*} [CommRing K] (x z a b c : K)
    (hx : a = b) (hz : z = 0 ∨ c = b) :
    (1-x^2)*a+x^2*b-2*x*z*(b-c) = b ∧ 2*z*(b-c) = 0 := by
  rcases hz with h | h <;> rw [hx, h] <;> constructor <;> ring

-- Two exact identities in the quotient by elements of valuation > 1.
theorem simpleFactor {R : Type*} [CommRing R] (a b θ d : R) (j : ℕ)
    (h1 : a^j * b = 1) (h2 : b^(j+1) = 1) (ht : θ^j = 1)
    (hd : d * (a^j - (θ*b)^j) = a - θ*b) : a = θ*b := by
  rw [pow_succ] at h2
  have he : a^j = b^j := by
    calc
      a^j = a^j * (b^j * b) := by rw [h2, mul_one]
      _ = b^j * (a^j * b) := by ring
      _ = b^j := by rw [h1, mul_one]
  rw [mul_pow, ht, one_mul, he, sub_self, mul_zero] at hd
  exact sub_eq_zero.mp hd.symm

theorem allDifferences {R : Type*} [CommRing R] (u v θ t : R) (B : ℕ)
    (hu : u^B = 1+t*θ*u) (hv : v^B = 1+t*θ*v)
    (hm : (u-v)^B = u^B-v^B) : (u-v)^B = t*θ*(u-v) := by
  rw [hm, hu, hv]; ring

theorem depth (B ρ σ : ℚ) (hB : 3 ≤ B) (hρ : 0 < ρ)
    (hs : (B-1)*σ = ρ) (hl : 2*ρ ≤ 1) :
    0 < σ ∧ ρ+σ < 1 ∧ ρ ≤ 1-ρ := by
  have h : 0 < σ := by
    by_contra! hh
    have ht := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ B-1 by linarith) hh
    linarith
  exact ⟨h, by nlinarith, by linarith⟩

theorem boundary (B p δ σ : ℚ) (hp : p ≤ B) (hb : 0 < B)
    (hs : (B-1)*σ = B*δ) (hs' : 0 < σ) :
    (p-1)*σ ≤ p*δ := by
  have he : B*(σ-δ) = σ := by linarith
  have hh : 0 < σ-δ := by
    by_contra! hn
    have ht := mul_nonpos_of_nonneg_of_nonpos hb.le hn
    linarith
  nlinarith

theorem restore (ρ h e : ℚ) (hh : 1 ≤ h) (hr : 0 ≤ ρ) (he : 1-ρ < e) :
    1 < h*ρ+e := by nlinarith

theorem digit {B x y i j : ℕ} (hi : i < B) (hj : j < B)
    (h : x*B+j = y*B+i) : x = y ∧ i = j := by
  have e : x = y := by
    rcases lt_trichotomy x y with a|a|a
    · have k := Nat.mul_le_mul_right B (show x+1 ≤ y from a)
      rw [Nat.add_mul, one_mul] at k
      omega
    · exact a
    · have k := Nat.mul_le_mul_right B (show y+1 ≤ x from a)
      rw [Nat.add_mul, one_mul] at k
      omega
  subst y
  exact ⟨rfl, by omega⟩

end Layer
#print axioms Layer.three
#print axioms Layer.recover
#print axioms Layer.simpleFactor
#print axioms Layer.allDifferences
#print axioms Layer.depth
#print axioms Layer.boundary
#print axioms Layer.restore
#print axioms Layer.digit
