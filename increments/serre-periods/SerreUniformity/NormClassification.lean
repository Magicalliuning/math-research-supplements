import SerreUniformity.SmallNorms
import SerreUniformity.SmallDiscriminants

/-!
# From principal norms to the thirteen order discriminants

A primitive leading coefficient in the principal class is the norm
of a primitive lattice vector. Four times that norm has the form
x² + d y², and y = 0 forces the coefficient to be one.
-/

namespace SerreUniformity

/-- Only the primitive representations by powers p, p², p³ are needed. -/
def PrincipalRepresentations (d : ℕ) : Prop :=
  ∀ p k b c : ℕ, p.Prime → 1 ≤ k → k ≤ 3 → 4 * p ^ k * c = b ^ 2 + d →
    ¬ (p ∣ b ∧ p ∣ c) →
    ∃ x y : ℤ, Int.gcd x y = 1 ∧
      4 * (p : ℤ) ^ k = (2 * x + (d % 2 : ℕ) * y) ^ 2 + (d : ℤ) * y ^ 2

theorem obstruction_of_principal {d : ℕ} (h : PrincipalRepresentations d) :
    SmallFormObstruction d := by
  intro p k b c hp hk hk' hs hq
  by_contra bad
  obtain ⟨x, y, hg, hn⟩ := h p k b c hp hk hk' hq bad
  have hs' : 4 * (p : ℤ) ^ k < (d : ℤ) := by exact_mod_cast hs
  by_cases hy : y = 0
  · subst y
    simp [Int.gcd] at hg
    have hx : x = 1 ∨ x = -1 := by omega
    have hp' : 1 < p ^ k := Nat.one_lt_pow (by omega : k ≠ 0) hp.one_lt
    have hpow : (1 : ℤ) < (p : ℤ) ^ k := by exact_mod_cast hp'
    rcases hx with rfl|rfl <;> norm_num at hn <;> linarith
  · have hy2 : (1 : ℤ) ≤ y ^ 2 := by nlinarith [sq_pos_of_ne_zero hy]
    have hle := le_mul_of_one_le_right (Int.natCast_nonneg d) hy2
    linarith [sq_nonneg (2 * x + ((d % 2 : ℕ) : ℤ) * y)]

/-- If the first sieve leaves a prime d ≤ 324, the finite split witness
provides a primitive form of leading coefficient p < d/4. -/
theorem class_discriminant_of_bound {d : ℕ} (hd : 0 < d)
    (hm : d % 4 = 0 ∨ d % 4 = 3) (h : SmallFormObstruction d)
    (bound : d.Prime → d % 8 = 3 → d ≤ 324) :
    -(d : ℤ) ∈ cmDiscriminants := by
  rcases discriminant_shape hd hm h with hl | ⟨_, hp, h8⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  by_cases good : d ∈ ({3, 11, 19, 43, 67, 163} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at good
    rcases good with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨p, hpr, hlt, t, c, hc⟩ :=
    exists_small_split_witness_of_le_324 (bound hp h8) h8 good
  have hr : 4 * p ^ 1 * c = (2 * t + 1) ^ 2 + d := by
    have eq : 4 * ((d + 1) / 4) = d + 1 := by omega
    calc
      _ = 4 * (p * c) := by ring
      _ = 4 * (t * t + t + (d + 1) / 4) := by rw [hc]
      _ = _ := by rw [mul_add 4 (t * t + t), eq]; ring
  have hb := (h p 1 (2 * t + 1) c hpr le_rfl (by decide) (by simpa using hlt) hr).1
  have hv : p ∣ d := by
    apply (Nat.dvd_add_right (dvd_pow hb (by decide : 2 ≠ 0))).mp
    rw [← hr, pow_one]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have he := (Nat.prime_dvd_prime_iff_eq hpr hp).mp hv
  omega

#print axioms obstruction_of_principal
#print axioms class_discriminant_of_bound
end SerreUniformity
