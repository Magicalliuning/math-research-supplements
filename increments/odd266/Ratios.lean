import Switch

/-!
# Infinite family of impossible changes of odd part in A266191
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).

Related work: J. V. F. Meleshko, Automata and Ratio Sets (2022),
https://hdl.handle.net/10012/18952, Observation 39 and Conjecture 41.
The ratios here are nonintegral. No claim about that integer conjecture.

If X,Y are fibbinary, the ratio X/Y cannot equal
(14 t - 2)/(21 t + 6) for t = 4^k, k ≥ 1.
Read integer prefixes from the most significant end. Their discrepancy
is S = (21 t + 6) X - (14 t - 2) Y. Each appended digit pair (p,q)
replaces S by 2 S + (21 t + 6) p - (14 t - 2) q. Necessary bounds on S
propagate backwards. Hence all prefixes lie in a short list of states,
none of which can reach zero after the first nonzero bit.
-/

namespace Odd266.Ratio
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R2

def U (t : ℕ) : ℤ := 14 * (t : ℤ) - 2
def V (t : ℕ) : ℤ := 21 * (t : ℤ) + 6
def S (t x y : ℕ) : ℤ := V t * x - U t * y

def feasible (t x y : ℕ) : Prop :=
  (if x%2 = 0 then -2 * V t else - V t) < 3 * S t x y ∧
  3 * S t x y < (if y%2 = 0 then 2 * U t else U t)

def track (k t x y : ℕ) : Prop :=
  (x = 0 ∧ y = 0) ∨
  (∃ j ≤ k, S t x y = 6 * ((4^j : ℕ) : ℤ) - 14 * t - 4 ∧ x%2 = 0) ∨
  (∃ j ≤ k, S t x y = 12 * ((4^j : ℕ) : ℤ) - 7 * t - 2 ∧ x%2 = 1) ∨
  (S t x y = -4 * (t : ℤ) - 2 ∧ y%2 = 1)

lemma drop_bit {n : ℕ} (h : IsFibbinary n) :
    IsFibbinary (n/2) ∧ (n/2%2 = 1 → n%2 = 0) := by
  have hbit (i : ℕ) : (n.testBit i && n.testBit (i+1)) = false := by
    have h' := congrArg (fun m : ℕ => m.testBit i) h
    change (n &&& (n >>> 1)).testBit i = (0 : ℕ).testBit i at h'
    rwa [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit, Nat.add_comm 1 i] at h'
  constructor
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit, Nat.add_comm 1 i]
    have hh := hbit (i+1)
    rw [Nat.testBit_add n i 1, Nat.testBit_add n (i+1) 1, pow_one] at hh
    exact hh
  · intro h1
    have hh := hbit 0
    rw [Nat.testBit_add n 0 1, pow_one, Nat.testBit_zero, Nat.testBit_zero] at hh
    by_contra h0
    simp [h1,show n%2 = 1 by omega] at hh

lemma append_formula (t x y : ℕ) :
    S t x y = 2 * S t (x/2) (y/2) +
      (if x%2 = 0 then 0 else V t) - (if y%2 = 0 then 0 else U t) := by
  have hx : (x : ℤ) = 2 * ((x/2 : ℕ) : ℤ) + ((x%2 : ℕ) : ℤ) := by omega
  have hy : (y : ℤ) = 2 * ((y/2 : ℕ) : ℤ) + ((y%2 : ℕ) : ℤ) := by omega
  unfold S
  rw [hx,hy]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one y with g | g <;> simp [h,g] <;> ring

lemma parent {t x y : ℕ} (ht : 4 ≤ t) (h : feasible t x y)
    (hx : x/2%2 = 1 → x%2 = 0) (hy : y/2%2 = 1 → y%2 = 0) :
    feasible t (x/2) (y/2) := by
  unfold feasible at *
  rw [append_formula] at h
  unfold V U at *
  split_ifs at * <;> omega

lemma advance {k t x y : ℕ} (ht : 4 ≤ t) (he : t = 4^k) (h : feasible t x y)
    (hx : x/2%2 = 1 → x%2 = 0) (hy : y/2%2 = 1 → y%2 = 0)
    (prev : track k t (x/2) (y/2)) : track k t x y := by
  have step := append_formula t x y
  unfold feasible at h
  unfold V U at h step
  rcases prev with ⟨h₁,h₂⟩ | ⟨j,hj,hs,_⟩ | ⟨j,hj,hs,hp⟩ | ⟨hs,hq⟩
  · have hz : S t (x/2) (y/2) = 0 := by simp [S,h₁,h₂]
    by_cases hzero : x = 0 ∧ y = 0
    · exact Or.inl hzero
    refine Or.inr (Or.inl ⟨0, Nat.zero_le _, ?_⟩)
    rw [pow_zero]
    split_ifs at h step <;> omega
  · have hj' : 4^j ≤ t := he ▸ Nat.pow_le_pow_right (by decide) hj
    refine Or.inr (Or.inr (Or.inl ⟨j,hj,?_⟩))
    split_ifs at h step <;> omega
  · rcases hj.eq_or_lt with hje | hjl
    · subst j
      rw [← he] at hs
      apply Or.inr; apply Or.inr; apply Or.inr
      split_ifs at h step <;> omega
    · have hj' : 4^j * 4 ≤ t := by rw [he, ← pow_succ]; exact Nat.pow_le_pow_right (by decide) hjl
      refine Or.inr (Or.inl ⟨j+1,hjl,?_⟩)
      rw [pow_succ]
      split_ifs at h step <;> omega
  · refine Or.inr (Or.inl ⟨k,le_rfl,?_⟩)
    rw [← he]
    split_ifs at h step <;> omega

theorem prefix_track {k t : ℕ} (ht : 4 ≤ t) (he : t = 4^k)
    (x y : ℕ) (fx : IsFibbinary x) (fy : IsFibbinary y)
    (h : feasible t x y) : track k t x y := by
  by_cases hz : x = 0 ∧ y = 0
  · exact Or.inl hz
  obtain ⟨fx',hx⟩ := drop_bit fx
  obtain ⟨fy',hy⟩ := drop_bit fy
  exact advance ht he h hx hy (prefix_track ht he (x/2) (y/2) fx' fy' (parent ht h hx hy))
termination_by x+y
decreasing_by omega

theorem impossible {k t x y : ℕ} (ht : 4 ≤ t) (he : t = 4^k)
    (fx : IsFibbinary x) (fy : IsFibbinary y) (eq : V t * x = U t * y) : x = 0 ∧ y = 0 := by
  have hz : S t x y = 0 := sub_eq_zero.mpr eq
  have hf : feasible t x y := by
    unfold feasible
    rw [hz]
    unfold V U
    split_ifs <;> omega
  rcases prefix_track ht he x y fx fy hf with h | ⟨j,hj,hs,_⟩ | ⟨j,hj,hs,_⟩ | ⟨hs,_⟩
  · exact h
  · have hj' : 4^j ≤ t := by rw [he]; exact Nat.pow_le_pow_right (by decide) hj
    omega
  · rcases hj.eq_or_lt with hje | hjl
    · subst j
      rw [← he] at hs
      omega
    · have hj' : 4^j * 4 ≤ t := by rw [he, ← pow_succ]; exact Nat.pow_le_pow_right (by decide) hjl
      omega
  · omega

end Odd266.Ratio
