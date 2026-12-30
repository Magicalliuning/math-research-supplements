import SerreUniformity.NormDescent
import SerreUniformity.Avoidance
import SerreUniformity.SmallNorms
import Mathlib.Tactic.Positivity

/-!
# A principal-norm test outside a finite set of primes

One bound common to all split primes of a fixed order suffices. The
representation hypothesis at a large prime asks for one element of that
norm. It does not prescribe which of the two conjugate primes it generates.
-/
namespace SerreUniformity

def LargeSplitNorms (d : ℕ) : Prop :=
  ∃ B : ℕ, ∀ l : ℕ, l.Prime → B < l →
    (∃ x y : ℤ, ¬ (l : ℤ) ∣ y ∧ (l : ℤ) ∣ orderNorm (d % 2 : ℕ) ((d + d % 2) / 4 : ℕ) x y) →
    ∃ u v : ℤ, orderNorm (d % 2 : ℕ) ((d + d % 2) / 4 : ℕ) u v = l

theorem order_identity {d : ℕ} (hm : d % 4 = 0 ∨ d % 4 = 3) (x y : ℤ) :
    4 * orderNorm (d % 2 : ℕ) ((d + d % 2) / 4 : ℕ) x y =
      (2 * x + (d % 2 : ℕ) * y) ^ 2 + (d : ℤ) * y ^ 2 := by
  have eq : 4 * (((d + d % 2) / 4 : ℕ) : ℤ) = ((d % 2 : ℕ) : ℤ) ^ 2 + d := by
    have : d % 2 = 0 ∨ d % 2 = 1 := by omega
    rcases this with h|h <;> rw [h] <;> norm_num <;> omega
  unfold orderNorm
  linear_combination y ^ 2 * eq

theorem small_forms_of_split_norms {d : ℕ} (hd : 0 < d)
    (hm : d % 4 = 0 ∨ d % 4 = 3) (hsplit : LargeSplitNorms d) :
    SmallFormObstruction d := by
  obtain ⟨B, split⟩ := hsplit
  intro p k b c hp hk _ hsmall he
  by_contra hbad
  obtain ⟨x, y, hy, hy2, hpy, hav⟩ := avoid_small_primes hp hk hbad (max B 2)
  let A := p ^ k
  let n := formValue A b c x y
  let t : ℤ := (d % 2 : ℕ)
  let C : ℤ := ((d + d % 2) / 4 : ℕ)
  have hpos : 0 < c := by
    by_contra! h
    have hc : c = 0 := by omega
    rw [hc, mul_zero] at he
    omega
  have hn : 0 < n := by unfold n formValue; positivity
  have parity : b % 2 = d % 2 := by
    have hb : b ^ 2 % 2 = b % 2 := by
      rw [sq, Nat.mul_mod]
      have : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases this with e|e <;> rw [e] <;> decide
    rw [mul_assoc 4] at he
    omega
  let X : ℤ := (A : ℤ) * x + ((b / 2 : ℕ) : ℤ) * y
  have hlin : 2 * X + t * y = 2 * (A : ℤ) * x + (b : ℤ) * y := by
    have hb : 2 * ((b / 2 : ℕ) : ℤ) + t = b := by unfold t; omega
    unfold X
    linear_combination (y : ℤ) * hb
  have hN : orderNorm t C X y = (A : ℤ) * n := by
    have he' : 4 * (A : ℤ) * c = (b : ℤ) ^ 2 + d := by exact_mod_cast he
    have h := order_identity hm X y
    rw [hlin] at h
    unfold n formValue
    push_cast
    apply mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0)
    linear_combination h - (y : ℤ) ^ 2 * he'
  have hall (l : ℕ) (hl : l.Prime) (hln : l ∣ n) : ∃ u v : ℤ, orderNorm t C u v = l := by
    have hbig : max B 2 < l := lt_of_not_ge (fun hle => hav l hl hle hln)
    apply split l hl (by omega)
    refine ⟨X, y, ?_, ?_⟩
    · intro hv
      have hv' : l ∣ y := by exact_mod_cast hv
      have := Nat.le_of_dvd hy hv'
      omega
    · rw [hN]
      exact dvd_mul_of_dvd_right (by exact_mod_cast hln : (l : ℤ) ∣ (n : ℤ)) _
  obtain ⟨u, v, huv, hdiv⟩ := strip_represented_factors t C X y A n hn hN hall
  have h4 := order_identity hm u v
  rw [huv] at h4
  have hs : 4 * (A : ℤ) < d := by exact_mod_cast hsmall
  have hv : v = 0 := by
    by_contra hv
    have hv2 : (1 : ℤ) ≤ v ^ 2 := by nlinarith [sq_pos_of_ne_zero hv]
    have hle := le_mul_of_one_le_right (Int.natCast_nonneg d) hv2
    linarith [sq_nonneg (2 * u + ((d % 2 : ℕ) : ℤ) * v)]
  subst v
  simp [orderNorm] at huv
  have hpu : (p : ℤ) ∣ u := by
    have hpp : (p : ℤ) ∣ u * u := by
      rw [← sq, huv]
      exact_mod_cast dvd_pow (dvd_refl p) (by omega : k ≠ 0)
    exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hpp).elim id id
  exact hpy (by exact_mod_cast (hdiv p hpu (dvd_zero _)).2)

#print axioms small_forms_of_split_norms
end SerreUniformity
