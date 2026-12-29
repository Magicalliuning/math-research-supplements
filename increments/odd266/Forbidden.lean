import Ratios

/-!
# Forbidden transitions and candidate pairs for A266191
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
For k ≥ 0, u = (112 * 4^k - 1) / 3 and v = 56 * 4^k + 1.
The two targets satisfy the mod-four test and the strict leading-bit
interval test, yet share no compatible pair of positive factors.
-/

namespace Odd266.Ratio

open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R2

def u (k : ℕ) := (112 * 4^k - 1) / 3
def v (k : ℕ) := 56 * 4^k + 1

theorem arithmetic (k : ℕ) :
    3 * u k + 1 = 112 * 4^k ∧ 2 * v k = 3 * u k + 3 ∧
    u k % 4 = 1 ∧ v k % 4 = 1 ∧
    3 * v k < 8 * u k ∧ 3 * u k < 2 * v k ∧ 0 < u k := by
  have hp : 0 < 4^k := by positivity
  have hm : 4^k % 3 = 1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ]; omega
  unfold u v
  omega

theorem strict (k : ℕ) : u k < u (k+1) ∧ v k < v (k+1) := by
  have hp : 0 < 4^k := by positivity
  unfold u v
  rw [pow_succ]
  omega

theorem no_quotient (k x y : ℕ) (fx : IsFibbinary x) (fy : IsFibbinary y)
    (h : v k * x = u k * y) : x = 0 ∧ y = 0 := by
  have hp : 0 < 4^k := by positivity
  have ht : 4 ≤ 16 * 4^k := by omega
  have he : 16 * 4^k = 4^(2+k) := by rw [pow_add]; rfl
  have ha := arithmetic k
  have hcast : 3 * (u k : ℤ) + 1 = 112 * (4 : ℤ)^k := by exact_mod_cast ha.1
  have hv : V (16 * 4^k) = 6 * (v k : ℤ) := by unfold V v; push_cast; ring
  have hu : U (16 * 4^k) = 6 * (u k : ℤ) := by unfold U; push_cast; omega
  apply impossible ht he fx fy
  rw [hv,hu,mul_assoc,mul_assoc]
  exact congrArg (fun z : ℤ => 6 * z) (by exact_mod_cast h : (v k : ℤ) * x = (u k : ℤ) * y)

theorem no_common_multiplier (k m : ℕ) (hm : 0 < m) :
    ¬ (IsFibbinary (u k * m) ∧ IsFibbinary (v k * m)) := by
  rintro ⟨hx,hy⟩
  have h := no_quotient k _ _ hx hy (by ring)
  exact (Nat.mul_pos (arithmetic k).2.2.2.2.2.2 hm).ne' h.1

theorem no_37_57 (m : ℕ) (hm : 0 < m) :
    ¬ (IsFibbinary (37 * m) ∧ IsFibbinary (57 * m)) :=
  no_common_multiplier 0 m hm

/-- Even delayed tests cannot try both targets on this same pair. -/
theorem incompatible_at (k d i : ℕ) (hd : 0 < d) (hi : 2 ≤ i) :
    ¬ (IsFibbinary (d * u k * a (i+2) * a (i+1)) ∧
       IsFibbinary (d * v k * a (i+2) * a (i+1))) := by
  intro h
  apply no_common_multiplier k (d * a (i+2) * a (i+1))
    (Nat.mul_pos (Nat.mul_pos hd (a_pos (by omega))) (a_pos (by omega)))
  rw [show u k * (d * a (i+2) * a (i+1)) = d * u k * a (i+2) * a (i+1) by ring,
      show v k * (d * a (i+2) * a (i+1)) = d * v k * a (i+2) * a (i+1) by ring]
  exact h

lemma available {i w : ℕ} (hi : 2 ≤ i) (h : Ray i w ∨ Ray (i+3) w) :
    IsFibbinary (w * a (i+2) * a (i+1)) := by
  rcases h with ⟨e,he⟩ | ⟨e,he⟩
  · have hf := triple_fibbinary (n := i-1) (by omega)
    rw [show i-1+3 = i+2 by omega,show i-1+2 = i+1 by omega,show i-1+1 = i by omega,he] at hf
    apply (fibbinary_pow_two_mul_iff e _).mp
    rwa [show 2^e * (w * a (i+2) * a (i+1)) = a (i+2) * a (i+1) * (2^e*w) by ring]
  · have hf := triple_fibbinary (n := i) (by omega)
    rw [he] at hf
    apply (fibbinary_pow_two_mul_iff e _).mp
    rwa [← mul_assoc, ← mul_assoc]

/-- The exclusion also covers a proposed alternative to the actual winner. -/
theorem forbidden_test (k d i : ℕ) (hd : 0 < d) (hi : 2 ≤ i) :
    (Ray i (d * u k) ∨ Ray (i+3) (d * u k) →
       ¬ IsFibbinary (d * v k * a (i+2) * a (i+1))) ∧
    (Ray i (d * v k) ∨ Ray (i+3) (d * v k) →
       ¬ IsFibbinary (d * u k * a (i+2) * a (i+1))) := by
  exact ⟨fun h hf => incompatible_at k d i hd hi ⟨available hi h,hf⟩,
         fun h hf => incompatible_at k d i hd hi ⟨hf,available hi h⟩⟩

theorem no_transition (k d i : ℕ) (hd : 0 < d) (hi : 2 ≤ i) :
    ¬ ((Ray i (d * u k) ∧ Ray (i+3) (d * v k)) ∨
       (Ray i (d * v k) ∧ Ray (i+3) (d * u k))) := by
  rintro (⟨ha,hb⟩|⟨ha,hb⟩)
  · exact (forbidden_test k d i hd hi).1 (.inl ha) (available hi (.inr hb))
  · exact (forbidden_test k d i hd hi).2 (.inl ha) (available hi (.inr hb))

end Odd266.Ratio
