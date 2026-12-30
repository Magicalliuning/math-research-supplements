import BabaiSeressPinnedOverlap

/-!
# 从移动至多四分之一点的词得到短三循环

对 `n ≥ 400`，若已知一个长至多 `K` 的非平凡词，移动 `k ≤ n/4` 个点，
则可得到长至多 `4*(K+2*(2*n^6+n^3))*k^12` 的三循环。证明按 `k` 强归纳，
每次将移点数缩小到至多 `7k/8`，而带有加性余量的词长至多增至四倍。
-/

namespace BabaiSeressQuarterSupport

open Equiv Equiv.Perm BabaiSeressDiameterTransfer BabaiSeressPinnedOverlap

private theorem shrink_power {j k : ℕ} (h : 8*j ≤ 7*k) : 4*j^12 ≤ k^12 := by
  have hpow := Nat.pow_le_pow_left h 12
  rw [mul_pow, mul_pow] at hpow
  have factor : 4*7^12 ≤ (8:ℕ)^12 := by decide
  exact Nat.le_of_mul_le_mul_left (by
    calc
      8^12*(4*j^12) = 4*(8^12*j^12) := by ring
      _ ≤ 4*(7^12*k^12) := Nat.mul_le_mul_left _ hpow
      _ = (4*7^12)*k^12 := by ring
      _ ≤ 8^12*k^12 := Nat.mul_le_mul_right _ factor) (by decide : 0 < (8:ℕ)^12)

variable {X : Type*} [Fintype X] [DecidableEq X] {S : Set (alternatingGroup X)}

theorem three_cycle_of_quarter_support (gen : Subgroup.closure S = ⊤)
    (hn : 400 ≤ Fintype.card X) {K : ℕ} (p : alternatingGroup X) (hp : Short S K p)
    (ne : p ≠ 1) (small : 4*(p : Perm X).support.card ≤ Fintype.card X) :
    ∃ c : alternatingGroup X, (c : Perm X).IsThreeCycle ∧
      Short S (4*(K+2*(2*Fintype.card X^6 + Fintype.card X^3)) * (p : Perm X).support.card^12) c := by
  classical
  let n := Fintype.card X
  let B := n^3*(2*n^3)+n^3
  have base (k K : ℕ) (p : alternatingGroup X) (hk : (p : Perm X).support.card = k)
      (hp : Short S K p) (ne : p ≠ 1) (small : 4*k ≤ n) :
      ∃ c : alternatingGroup X, (c : Perm X).IsThreeCycle ∧ Short S (4*(K+2*B)*k^12) c := by
    induction k using Nat.strong_induction_on generalizing K p with
    | h k ih =>
      have p_ne : (p : Perm X) ≠ 1 := fun e => ne (Subtype.ext e)
      have two := two_le_card_support_of_ne_one p_ne
      rw [hk] at two
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (p : Perm X).support.card by omega)
      have outside : (p : Perm X).support.card < (Finset.univ : Finset X).card := by
        change _ < n
        omega
      obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card outside
      obtain ⟨q, i, nq, cost, avg, bound⟩ := reduce_by_short_conjugation gen (by omega) p hp a y ha hy
      rw [hk] at avg
      change (n-2)*i ≤ (k-2)*(k-1) at avg
      change Short S (4*K+4*B) q at cost
      let j := (q : Perm X).support.card
      change j ≤ 3*(i+1) at bound
      by_cases tiny : k < 18
      · have lim : (k-2)*(k-1) ≤ 15*16 := Nat.mul_le_mul (by omega) (by omega)
        have h0 : i = 0 := by
          by_contra! pos
          have lower := Nat.mul_le_mul_left (n-2) (show 1 ≤ i by omega)
          have hn' : 400 ≤ n := hn
          omega
        have jtwo := two_le_card_support_of_ne_one (show (q : Perm X) ≠ 1 from
          fun eq => nq (Subtype.ext eq))
        have jthree : j = 3 := by
          by_contra! e
          have eq2 : (q : Perm X).support.card = 2 := by change j = 2; change 2 ≤ j at jtwo; omega
          have bad := (card_support_eq_two.mp eq2).sign_eq.symm.trans
            (mem_alternatingGroup.mp q.property)
          norm_num at bad
        refine ⟨q, card_support_eq_three_iff.mp jthree, short_mono ?_ cost⟩
        calc
          _ ≤ 4*(K+2*B) := by omega
          _ ≤ _ := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
      · have four : 4*i ≤ k-1 := by
          apply Nat.le_of_mul_le_mul_left _ (show 0 < k-2 by omega)
          calc
            (k-2)*(4*i) = (4*(k-2))*i := by ring
            _ ≤ (n-2)*i := Nat.mul_le_mul_right _ (by omega)
            _ ≤ _ := avg
        have ratio : 8*j ≤ 7*k := by omega
        obtain ⟨c, hc, cc⟩ := ih j (by omega) (4*K+4*B) q rfl cost nq (by omega)
        refine ⟨c, hc, short_mono ?_ cc⟩
        calc
          _ ≤ 4*(4*(K+2*B))*j^12 := by gcongr; omega
          _ = 4*(K+2*B)*(4*j^12) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (shrink_power ratio)
  obtain ⟨c, hc, cc⟩ := base _ K p rfl hp ne small
  exact ⟨c, hc, by convert cc using 1; dsimp [B, n]; ring⟩

/-- The initial nonidentity word is the only additional hypothesis on the
generators. All intermediate conjugators use the original generating set. -/
theorem conjecture_iff_quarter_support :
    (type_of% @BabaiSeressConjectures.babai_seress_conjecture_alternating) ↔
      ∃ D : ℕ, ∀ n : ℕ, 400 ≤ n → ∀ S : Set (alternatingGroup (Fin n)),
        Subgroup.closure S = ⊤ → ∃ p : alternatingGroup (Fin n), p ≠ 1 ∧
          Short S (n^D) p ∧ 4*(p : Perm (Fin n)).support.card ≤ n := by
  rw [conjecture_iff_short_three_cycle]
  constructor
  · rintro ⟨D, cycle⟩
    refine ⟨D, fun n hn S gen => ?_⟩
    obtain ⟨p, hc, cost⟩ := cycle n (by omega) S gen
    refine ⟨p, ?_, cost, by rw [hc.card_support]; omega⟩
    intro e
    have eq := hc.card_support
    simp [e] at eq
  · rintro ⟨D, witness⟩
    let E := max D 6
    let C := max 400 (E+13)
    refine ⟨C, fun n hn S gen => ?_⟩
    by_cases big : 400 ≤ n
    · obtain ⟨p, ne, hp, small⟩ := witness n big S gen
      obtain ⟨c, hc, cost⟩ := three_cycle_of_quarter_support gen (by simpa) p hp ne (by simpa)
      rw [Fintype.card_fin] at cost
      have hD : n^D ≤ n^E := Nat.pow_le_pow_right (by omega) (le_max_left ..)
      have h6 : n^6 ≤ n^E := Nat.pow_le_pow_right (by omega) (le_max_right ..)
      have h3 : n^3 ≤ n^E := Nat.pow_le_pow_right (by omega) (by dsimp [E]; omega)
      have sup : (p : Perm (Fin n)).support.card ≤ n := by omega
      refine ⟨c, hc, short_mono ?_ cost⟩
      calc
        _ ≤ (28*n^E)*n^12 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left sup _)
        _ ≤ (n*n^E)*n^12 := by gcongr; omega
        _ = n^(E+13) := by rw [pow_add]; ring
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (le_max_right ..)
    · let a : Fin n := ⟨0, by omega⟩
      let b : Fin n := ⟨1, by omega⟩
      let e : Fin n := ⟨2, by omega⟩
      have hc := isThreeCycle_swap_mul_swap_same
        (show a ≠ b by simp [a,b]) (show a ≠ e by simp [a,e]) (show b ≠ e by simp [b,e])
      let c : alternatingGroup (Fin n) := ⟨_, hc.mem_alternatingGroup⟩
      obtain ⟨g, cost, hit⟩ := short_transporter gen (1 : alternatingGroup (Fin n)) c
      have gc : g = c := by simpa using hit
      refine ⟨c, hc, short_mono ?_ (gc ▸ cost)⟩
      calc
        Fintype.card (alternatingGroup (Fin n)) ≤ Fintype.card (Perm (Fin n)) :=
          Fintype.card_le_of_injective _ Subtype.val_injective
        _ = n.factorial := by rw [Fintype.card_perm, Fintype.card_fin]
        _ ≤ n^n := n.factorial_le_pow
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by dsimp [C]; omega)

end BabaiSeressQuarterSupport

#print axioms BabaiSeressQuarterSupport.three_cycle_of_quarter_support
#print axioms BabaiSeressQuarterSupport.conjecture_iff_quarter_support
