import Join
import Proxy

/-!
# Exact local test at a shifted winner in A266191
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
-/

namespace Odd266.Reflect
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R2

def middle (r n z : ℕ) := IsFibbinary ((z / 2^n) % (8 * 2^(r+1)))

/-- The same short window works at either endpoint. -/
theorem window_at {m n u r : ℕ} (hm : 1 ≤ m)
    (hv : Ray (m+4) (proxy n u) ∨ Ray (m+1) (proxy n u))
    (hs : u * pair m ≤ 2^(r+1) * (2^(n+1))^2) :
    IsFibbinary (u * a (m+3) * a (m+2)) ↔ middle r n (u * pair m) := by
  have ht := (strip_pair m _).mp (hv.elim winner_test (outgoing_test hm))
  rw [proxy,mul_assoc] at ht
  rw [strip_pair]
  exact window hs ht

theorem window_prefix {m n u r e : ℕ} (hu : 0 < u)
    (hw : a (m+4) = 2^e * proxy n u)
    (hs : u * pair m ≤ 2^(r+1) * (2^(n+1))^2)
    (h : middle r n (u * pair m)) :
    ∀ j : ℕ, j ≤ e+(n+1) → 2^j*u ∈ terms m := by
  have ht := (strip_pair m _).mp (winner_test (w := proxy n u) ⟨e,hw⟩)
  rw [proxy,mul_assoc] at ht
  have hf := (strip_pair m u).mpr ((window hs ht).mpr h)
  intro j hj
  apply cheaper (by positivity)
  · rw [hw,proxy]
    calc
      2^j * u ≤ 2^(e+(n+1))*u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj)
      _ < _ := by rw [pow_add,mul_assoc]; gcongr; omega
  · rw [mul_assoc,mul_assoc]
    rw [mul_assoc] at hf
    exact fibbinary_pow_two_mul j _ hf

end Odd266.Reflect
