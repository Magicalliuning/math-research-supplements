import Continued

/-!
# Distinct positions for longer low-bit tests need not give any full test
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
An explicit non-greedy extension of the first thirteen terms of A266191.
-/

namespace Odd266.Continued
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R2 Odd266.State Odd266.Count

lemma halves (n : ℕ) :
    (∀ w, 2*w = x n → w ∈ history n) ∧
    (∀ w, 2*w = y n → w ∈ history n) ∧
    (∀ w, 2*w = z n → w ∈ history n) := by
  cases n with
  | zero =>
    rw [history,stage10]
    refine ⟨?_,?_,?_⟩ <;> intro w hw <;> simp [x,y,z] at hw ⊢ <;> omega
  | succ n =>
    have h := power_step n
    rw [history]
    refine ⟨fun w hw => ?_,fun w hw => ?_,fun w hw => ?_⟩
    · have he : w = x n := by omega
      simp [he]
    · by_cases he : n+1 < 5
      · have hmul : y (n+1) = 2 * y n := by
          simp only [y,if_pos he,if_pos (by omega : n < 5),pow_succ]
          ring
        have he' : w = y n := by omega
        simp [he']
      · rw [y,if_neg he,pow_succ] at hw
        omega
    · have he : w = z n := by omega
      simp [he]

lemma distinct_history (n : ℕ) : (history n).Nodup := by
  induction n with
  | zero => rw [history,stage10];decide
  | succ n ih =>
    rw [history,show [x n,y n,z n] = [x n]++[y n]++[z n] by rfl,
      ← List.append_assoc,← List.append_assoc]
    obtain ⟨h1,h2,h3⟩ := fresh n
    have append (l : List ℕ) (a : ℕ) (hl : l.Nodup) (ha : a ∉ l) :
        (l++[a]).Nodup := by
      simp [List.nodup_append,hl]
      rintro _ hm rfl
      exact ha hm
    apply append
    · exact append _ _ (append _ _ ih h1) h2
    · simpa [List.append_assoc] using h3

lemma odd_part {v e u : ℕ} (h : v = 2^e*u) (ho : Odd u) : core v = u := by
  have hv : 0 < v := by rw [h];have := ho.pos;positivity
  have he := oddPart_pow_two_mul e u
  rw [← h,core_spec v,oddPart_pow_two_mul,oddPart_of_odd (core_odd hv),oddPart_of_odd ho] at he
  exact he

lemma xcore (n : ℕ) : core (x n) = 1 :=
  odd_part (e := n+5) (by unfold x; rw [pow_add];ring) (by decide)
lemma zcore (n : ℕ) : core (z n) = 3 :=
  odd_part (e := n+4) (by unfold z; rw [pow_add];ring) (by decide)
lemma ycore {n : ℕ} (hn : 5 ≤ n) : core (y n) = 11 + 3*2^(n+3) := by
  rw [y,if_neg (by omega)]
  exact odd_part (e := 0) (by simp) (Nat.odd_iff.mpr (by rw [pow_succ];omega))

/-- At all three phases the full test for 5 fails eventually, even
after removal of powers of two. -/
theorem no_full {n : ℕ} (hn : 5 ≤ n) :
    ¬ IsFibbinary (5 * core (x n) * core (y n)) ∧
    ¬ IsFibbinary (5 * core (y n) * core (z n)) ∧
    ¬ IsFibbinary (5 * core (z n) * core (x (n+1))) := by
  rw [xcore,ycore hn,zcore,xcore]
  refine ⟨?_,?_,by unfold IsFibbinary;decide⟩
  · intro h
    have := Reflect.no_three h
    rw [pow_add] at this
    omega
  · rw [show 5 * (11 + 3*2^(n+3)) * 3 = 165+2^(n+3)*45 by ring]
    intro h
    have hl : 256 ≤ 2^(n+3) :=
      Nat.pow_le_pow_right (n := 2) (i := 8) (by decide) (by omega)
    have hbad := ((Reflect.blocks (n := n+2) 45 (b := 165) (show 165 < 2^(n+3) from lt_of_lt_of_le (by decide) hl)).mp h).2.1
    exact (by unfold IsFibbinary at hbad;revert hbad;decide)

theorem eventually_every_depth (k : ℕ) :
    ∀ n : ℕ, k+5 ≤ n → IsFibbinary ((5 * core (y n) * core (z n)) % 2^k) := by
  intro n hn
  rw [ycore (by omega),zcore, show 5 * (11 + 3*2^(n+3)) * 3 = 165+2^(n+3)*45 by ring]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (by omega : k ≤ n+3)
  rw [hd,pow_add,mul_assoc,Nat.add_mul_mod_self_left]
  exact Reflect.truncate _ _ (by unfold IsFibbinary;decide)

/-- The reduced-product tests can be taken at every byte depth,
with a single persistent phase, and still miss every full product. -/
theorem separation :
    (∀ j B : ℕ, ∃ n : ℕ, B ≤ n ∧
      IsFibbinary ((5 * core (y n) * core (z n)) % (4*256^j))) ∧
    ¬ (∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ IsFibbinary (5 * core (y n) * core (z n))) := by
  constructor
  · intro j B
    rw [show 4*256^j = 2^(2+8*j) by rw [pow_add,pow_mul];rfl]
    exact ⟨B+(2+8*j)+5,by omega,eventually_every_depth _ _ (by omega)⟩
  · intro h
    obtain ⟨n,hn,hf⟩ := h 5
    exact (no_full hn).2.1 hf

end Odd266.Continued
