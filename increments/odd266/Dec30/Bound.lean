import Mathlib

/-!
# Odd inventories and product order statistics for OEIS A266191

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
Source https://oeis.org/A266191 . Apache License 2.0.

The original definitions and supporting lemmas below are sourced from
lefttosolve2/open-math-agents at 6e465b48d2cfc7ffe9b22b0a9505328df9a7a2c2.
Only the definitions from the statement by Sudharsan Rajendiran are used.
Helpers from @MonMothma1ABY (#392646) and @Magicalliuning (#400372)
retain their proofs. The imports and namespace wrappers have been
adapted to include only the prerequisites in one independent module.
The new arguments begin in Odd266.Barrier.
-/

namespace OMA.S_oeis_a266191

/-- `k` is fibbinary: no two adjacent 1's in binary. -/
def IsFibbinary (k : ℕ) : Prop := k &&& (k >>> 1) = 0

/-- The term after the list `L` of previous terms. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ IsFibbinary (m * L.getLastD 0 * L.dropLast.getLastD 0)}

/-- `terms n = [a(1), ..., a(n+3)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1, 2, 3]
  | n + 1 => terms n ++ [next (terms n)]

/-- A266191(n), for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).getD (n - 1) 0

end OMA.S_oeis_a266191

-- PR #392646, @MonMothma1ABY. Bit, list and minimum lemmas.
namespace OMA.R_oeis_a266191_R1_H1_R1
open OMA.S_oeis_a266191
open Classical

lemma fib_bits (x : ℕ) : IsFibbinary x ↔
    ∀ i, (x.testBit i && x.testBit (i+1)) = false := by
  constructor
  · intro hf i
    have h := congrArg (fun v : ℕ => v.testBit i) hf
    change (x &&& (x >>> 1)).testBit i = (0 : ℕ).testBit i at h
    rwa [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit, Nat.add_comm 1 i] at h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit, Nat.add_comm 1 i]
    exact h i

lemma fib_join {x y r : ℕ} (hx : IsFibbinary x) (hy : IsFibbinary y)
    (hg : 2*x < 2^r) : IsFibbinary (x + 2^r*y) := by
  have hlt : x < 2 ^ r := by omega
  have low (i : ℕ) (hi : i < r) : (x + 2^r*y).testBit i = x.testBit i := by
    have h := Nat.testBit_mod_two_pow (x + 2^r*y) r i
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt] at h
    simpa only [hi, decide_true, Bool.true_and] using h.symm
  have high (i : ℕ) : (x + 2^r*y).testBit (i+r) = y.testBit i := by
    rw [Nat.testBit_add, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hlt, zero_add]
  apply (fib_bits _).mpr
  intro i
  rcases lt_trichotomy (i+1) r with h | h | h
  · rw [low _ (by omega), low _ h]
    exact (fib_bits _).mp hx i
  · rw [← h, pow_succ] at hg
    rw [low _ (by omega), Nat.testBit_lt_two_pow (show x < 2^i by omega)]
    rfl
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show r ≤ i by omega)
    rw [high, show j+r+1 = j+1+r by omega, high]
    exact (fib_bits _).mp hy j

lemma fib_double (x : ℕ) : IsFibbinary (2*x) ↔ IsFibbinary x := by
  have h : (2*x) &&& ((2*x) >>> 1) = 2 * (x &&& (x >>> 1)) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ i =>
      rw [Nat.testBit_shiftRight, Nat.testBit_succ, Nat.add_succ,
        Nat.testBit_succ, Nat.testBit_succ, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
        Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.testBit_and, Nat.testBit_shiftRight]
  unfold IsFibbinary
  rw [h]
  simp

lemma fib_scale (x r : ℕ) : IsFibbinary (x * 2 ^ r) ↔ IsFibbinary x := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, ← mul_assoc, mul_comm _ 2, fib_double, ih]

lemma last_append (L : List ℕ) (x : ℕ) :
    (L ++ [x]).getLastD 0 = x ∧ (L ++ [x]).dropLast = L := by
  constructor
  · cases L <;> simp [List.getLastD]
  · simp

lemma stable {n m : ℕ} (hle : n ≤ m) : terms n <+: terms m := by
  induction m, hle using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ m _ ih =>
    rw [terms]
    exact ih.trans (List.prefix_append _ _)

lemma len (n : ℕ) : (terms n).length = n+3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

lemma at_index {n i : ℕ} (hi : i < (terms n).length) :
    a (i+1) = (terms n)[i] := by
  simp only [a, Nat.add_sub_cancel]
  have hi' : i < (terms i).length := by rw [len]; omega
  rw [List.getD_eq_getElem _ _ hi']
  rcases le_total n i with h | h
  · exact ((stable h).getElem hi).symm
  · exact (stable h).getElem hi'

lemma occurs {x n : ℕ} (h : x ∈ terms n) : ∃ i : ℕ, 1 ≤ i ∧ a i = x := by
  obtain ⟨i, hi, hx⟩ := List.mem_iff_getElem.mp h
  exact ⟨i+1, by omega, (at_index hi).trans hx⟩

lemma a_next (n : ℕ) : a (n+4) = next (terms n) := by
  have hi : n+3 < (terms (n+1)).length := by rw [len]; omega
  have h := at_index hi
  refine h.trans ?_
  simp [terms, len]

lemma tail_values (n : ℕ) :
    (terms n).getLastD 0 = a (n+3) ∧ (terms n).dropLast.getLastD 0 = a (n+2) := by
  induction n with
  | zero =>
    have h2 : a 2 = 2 := at_index (n := 0) (i := 1) (by decide +kernel)
    have h3 : a 3 = 3 := at_index (n := 0) (i := 2) (by decide +kernel)
    rw [h2,h3]
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [terms, (last_append _ _).1, (last_append _ _).2, ih.1]
    exact ⟨(a_next n).symm, rfl⟩

lemma mem_index {i n : ℕ} (h : i < n+3) : a (i+1) ∈ terms n := by
  have hi : i < (terms n).length := by rwa [len]
  rw [at_index hi]
  exact List.getElem_mem hi

lemma winner {i k : ℕ} (hk : 0 < k) (hm : k ∉ terms i)
    (hf : IsFibbinary (k * (a (i+2) * a (i+3)))) :
    a (i+4) ∉ terms i ∧ a (i+4) ≤ k := by
  let S := {v : ℕ | 0 < v ∧ v ∉ terms i ∧
    IsFibbinary (v * (terms i).getLastD 0 * (terms i).dropLast.getLastD 0)}
  have hv : k ∈ S := by
    refine ⟨hk,hm,?_⟩
    rwa [(tail_values i).1, (tail_values i).2, mul_assoc, mul_comm (a (i+3))]
  rw [a_next]
  exact ⟨(Nat.sInf_mem (show S.Nonempty from ⟨k,hv⟩)).2.1, Nat.sInf_le hv⟩

end OMA.R_oeis_a266191_R1_H1_R1

-- PR #400372, @Magicalliuning, using ideas of #344571, #138224 and #240814.
namespace OMA.R_oeis_a266191_R1_H1_R1_H1_R1
open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R1_H1_R1
open Classical

lemma two : a 2 = 2 := at_index (n := 0) (i := 1) (by decide +kernel)
lemma three : a 3 = 3 := at_index (n := 0) (i := 2) (by decide +kernel)

/-- At the first step use 6 as a witness. Thereafter shift the
departing term until it exceeds the sum of the entire list. -/
lemma choice_spec (i : ℕ) : 0 < a (i+4) ∧ a (i+4) ∉ terms i ∧
    IsFibbinary (a (i+4) * a (i+3) * a (i+2)) := by
  have exists_base : ∃ b : ℕ, 0 < b ∧ IsFibbinary (b * a (i+3) * a (i+2)) := by
    cases i with
    | zero =>
      rw [two,three]
      exact ⟨6,by decide,by unfold IsFibbinary; decide⟩
    | succ j =>
      exact ⟨a (j+2),by
        cases j with
        | zero => rw [two]; decide
        | succ j =>
          cases j with
          | zero => rw [three]; decide
          | succ j => exact (choice_spec j).1,
        by
          have h := (choice_spec j).2.2
          rwa [show a (j+2) * a (j+1+3) * a (j+1+2) =
            a (j+4) * a (j+3) * a (j+2) by ring]⟩
  obtain ⟨b,hb,hf⟩ := exists_base
  let e := (terms i).sum+1
  have hbig : (terms i).sum < b*2^e := by
    have hp : e < 2^e := Nat.lt_two_pow_self
    exact lt_of_lt_of_le ((Nat.lt_succ_self _).trans hp) (Nat.le_mul_of_pos_left (2^e) hb)
  have le_sum (l : List ℕ) (m : ℕ) (h : m ∈ l) : m ≤ l.sum := by
    induction l with
    | nil => simp at h
    | cons x xs ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp h with he | hm
      · omega
      · exact (ih hm).trans (Nat.le_add_left _ _)
  have hfree : b*2^e ∉ terms i := fun hm => hbig.not_ge (le_sum _ _ hm)
  rw [a_next,← (tail_values i).1,← (tail_values i).2]
  refine Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ terms i ∧
    IsFibbinary (m * (terms i).getLastD 0 * (terms i).dropLast.getLastD 0)}) ?_
  refine ⟨b*2^e,by positivity,hfree,?_⟩
  rw [(tail_values i).1,(tail_values i).2,
    show b*2^e*a (i+3)*a (i+2) = b*a (i+3)*a (i+2)*2^e by ring,fib_scale]
  exact hf
termination_by i
decreasing_by all_goals omega

lemma positive (i : ℕ) : 0 < a (i+2) := by
  match i with
  | 0 => rw [two]; decide
  | 1 => rw [three]; decide
  | i+2 => exact (choice_spec i).1

lemma ordered {i j : ℕ} (h : i < j) : a (i+2) ≠ a (j+2) := by
  match j with
  | 0 => omega
  | 1 =>
    have : i = 0 := by omega
    rw [this,two,three]
    decide
  | j+2 =>
    intro he
    exact (choice_spec j).2.1 (he ▸ mem_index (i := i+1) (by omega))

lemma injective_shift : Function.Injective (fun i => a (i+2)) := by
  intro i j he
  rcases lt_trichotomy i j with h|h|h
  · exact (ordered h he).elim
  · exact h
  · exact (ordered h he.symm).elim

lemma down (n x : ℕ) (hx : 0 < x) (h : 2*x ∈ terms n) : x ∈ terms n := by
  induction n with
  | zero => simp [terms] at h ⊢; omega
  | succ n ih =>
    rw [terms,List.mem_append,List.mem_singleton,← a_next] at h ⊢
    rcases h with hm | he
    · exact Or.inl (ih hm)
    left
    by_contra hm
    have hf := (choice_spec n).2.2
    rw [← he,mul_comm (2:ℕ) x,show x*2*a (n+3)*a (n+2) =
      x*(a (n+2)*a (n+3))*2^1 by ring,fib_scale] at hf
    have := (winner hx hm hf).2
    omega

lemma core_mem (n x e : ℕ) (hx : 0 < x) (h : 2^e*x ∈ terms n) : x ∈ terms n := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ',mul_assoc] at h
    exact ih (down n _ (by positivity) h)

lemma core_odd {x : ℕ} (h : 0 < x) : Odd (x.divMaxPow 2) :=
  Nat.odd_iff.mpr (by have := Nat.not_dvd_divMaxPow (by decide : 1 < 2) h.ne'; omega)

lemma core_unique {x u e : ℕ} (h : x = 2^e * u) (ho : Odd u) : x.divMaxPow 2 = u := by
  have hp : 0 < x := by rw [h]; have := ho.pos; positivity
  have hc := core_odd hp
  have he := Nat.pow_padicValNat_mul_divMaxPow 2 x
  have hpow : 2^padicValNat 2 x * x.divMaxPow 2 = 2^e*u := he.trans h
  rcases lt_trichotomy (padicValNat 2 x) e with hlt|heq|hgt
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_lt hlt
    rw [hj,add_assoc,pow_add,mul_assoc] at hpow
    have := Nat.mul_left_cancel (show 0 < 2^padicValNat 2 x by positivity) hpow
    rw [this,pow_succ',mul_assoc] at hc
    exact (by have := Nat.odd_iff.mp hc; omega)
  · rw [heq] at hpow
    exact Nat.mul_left_cancel (by positivity) hpow
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_lt hgt
    rw [hj,add_assoc,pow_add,mul_assoc] at hpow
    have := Nat.mul_left_cancel (show 0 < 2^e by positivity) hpow
    rw [← this,pow_succ',mul_assoc] at ho
    exact (by have := Nat.odd_iff.mp ho; omega)

lemma core_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    (x*y).divMaxPow 2 = x.divMaxPow 2 * y.divMaxPow 2 := by
  apply core_unique (e := padicValNat 2 x + padicValNat 2 y) _ ((core_odd hx).mul (core_odd hy))
  rw [pow_add,mul_mul_mul_comm (2^_) (2^_), Nat.pow_padicValNat_mul_divMaxPow,
    Nat.pow_padicValNat_mul_divMaxPow]

lemma core_fib {x : ℕ} (hf : IsFibbinary x) : IsFibbinary (x.divMaxPow 2) := by
  apply (fib_scale _ (padicValNat 2 x)).mp
  rwa [mul_comm,Nat.pow_padicValNat_mul_divMaxPow]

lemma pattern (i : ℕ) :
    (a (i+2)).divMaxPow 2 % 4 = (if i%3 = 0 then 1 else 3) ∧
    (a (i+3)).divMaxPow 2 % 4 = (if i%3 = 2 then 1 else 3) := by
  induction i with
  | zero =>
    have h2 := core_unique (x := 2) (u := 1) (e := 1) rfl (by decide)
    have h3 := core_unique (x := 3) (u := 3) (e := 0) rfl (by decide)
    rw [two,three,h2,h3]
    decide
  | succ i ih =>
    have hx := positive i
    have hy := positive (i+1)
    have hz := positive (i+2)
    have hf := core_fib (choice_spec i).2.2
    rw [core_mul (Nat.mul_pos hz hy) hx,core_mul hz hy] at hf
    have ho := ((core_odd hz).mul (core_odd hy)).mul (core_odd hx)
    have hr : ((a (i+4)).divMaxPow 2 * (a (i+3)).divMaxPow 2 * (a (i+2)).divMaxPow 2)%4 = 1 := by
      let z := (a (i+4)).divMaxPow 2 * (a (i+3)).divMaxPow 2 * (a (i+2)).divMaxPow 2
      have hz0 : z%2 = 1 := Nat.odd_iff.mp ho
      have hb := (fib_bits z).mp hf 0
      rw [Nat.testBit_zero, Nat.testBit_eq_decide_div_mod_eq] at hb
      change z%4 = 1
      simp [hz0] at hb
      omega
    rw [Nat.mul_mod,Nat.mul_mod ((a (i+4)).divMaxPow 2) ((a (i+3)).divMaxPow 2) 4,ih.1,ih.2] at hr
    change (a (i+3)).divMaxPow 2 % 4 = _ ∧ (a (i+4)).divMaxPow 2 % 4 = _
    rw [ih.2]
    split_ifs at * <;> omega

lemma residue (i : ℕ) :
    (a (i+2)*a (i+3)).divMaxPow 2 % 4 = if i%3 = 1 then 1 else 3 := by
  rw [core_mul (positive i) (positive (i+1)),Nat.mul_mod,(pattern i).1,(pattern i).2]
  split_ifs <;> omega

end OMA.R_oeis_a266191_R1_H1_R1_H1_R1

/-!
# A266191. Costs of dyadic visits and the earlier odd inventory
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
Source https://oeis.org/A266191 .
Uses the list, bit and halving lemmas of #392646 and #400372.
The separated-copy construction is also used in ClassGrowth.lean
(Liuning Peng with Antigravity, class_one_finite_exp_growth).
Here the bound is local, with arbitrary residue and arbitrary cutoff.
-/

namespace Odd266.Barrier
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R1_H1_R1
open OMA.R_oeis_a266191_R1_H1_R1_H1_R1
open Classical

noncomputable def c (i : ℕ) := (a i).divMaxPow 2
noncomputable def e (i : ℕ) := padicValNat 2 (a i)
noncomputable def prod (m : ℕ) := (a (m+2)*a (m+3)).divMaxPow 2
noncomputable def inventory (m : ℕ) := (terms m).toFinset.filter Odd
noncomputable def colors (m r : ℕ) := (inventory m).filter (fun u => u%4=r)
noncomputable def peak (m : ℕ) := (inventory m).sup id

lemma rep (i : ℕ) : 2^(e i)*c i = a i := Nat.pow_padicValNat_mul_divMaxPow _ _

lemma posit {i : ℕ} (h : 1 ≤ i) : 0 < a i := by
  by_cases ht : 2 ≤ i
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' ht
    exact positive _
  rw [show i=1 by omega]
  exact (show 0 < 1 by decide)

lemma odd {i : ℕ} (h : 1 ≤ i) : Odd (c i) := core_odd (posit h)
lemma ppos (m : ℕ) : 0 < prod m :=
  (core_odd (Nat.mul_pos (positive m) (positive (m+1)))).pos

lemma from_terms {m i : ℕ} (hi : 1 ≤ i) (ht : i ≤ m+3) : a i ∈ terms m := by
  have hh := mem_index (n := m) (i := i-1) (by omega)
  rwa [Nat.sub_add_cancel hi] at hh

lemma in_stock {m i : ℕ} (hi : 1 ≤ i) (ht : i ≤ m+3) : c i ∈ inventory m := by
  refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ?_,odd hi⟩
  apply core_mem _ _ (e i) (odd hi).pos
  rw [rep]
  exact from_terms hi ht

lemma stock_mono {m n : ℕ} (h : m ≤ n) : inventory m ⊆ inventory n := by
  intro x hx
  obtain ⟨hx,ho⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
    ((stable h).subset (List.mem_toFinset.mp hx)),ho⟩

lemma plain_test (m u : ℕ) :
    IsFibbinary (u * (a (m+2)*a (m+3))) ↔ IsFibbinary (u*prod m) := by
  let p := a (m+2)*a (m+3)
  have he : u*p = u*prod m * 2^padicValNat 2 p := by
    unfold prod
    rw [mul_assoc,mul_comm _ (2^_),Nat.pow_padicValNat_mul_divMaxPow]
  change IsFibbinary (u*p) ↔ _
  rw [he,fib_scale]

lemma win_test (m : ℕ) : IsFibbinary (c (m+4) * prod m) := by
  apply (plain_test m _).mp
  apply (fib_scale _ (e (m+4))).mp
  rw [show c (m+4)*(a (m+2)*a (m+3))*2^e (m+4) =
    (2^e (m+4)*c (m+4))*a (m+3)*a (m+2) by ring,rep]
  exact (choice_spec m).2.2

lemma cheaper {m u : ℕ} (hu : 0 < u) (ha : u < a (m+4))
    (hf : IsFibbinary (u*prod m)) : u ∈ terms m := by
  by_contra hm
  exact ha.not_ge (winner hu hm ((plain_test m _).mpr hf)).2

/-- If a level is expensive compared to its preceding product, the
preceding inventory already contains a large odd value of the same color. -/
theorem prior_odd {m : ℕ} (h : 4 * c (m+4) * prod m < 2^e (m+4)) :
    ∃ w ∈ colors m (c (m+4)%4), a (m+4) < 2*w ∧ w < a (m+4) := by
  let u := c (m+4)
  let p := prod m
  have hu : Odd u := odd (by omega)
  have hu0 := hu.pos
  have hp : 0 < p := ppos _
  have hm : 4 ≤ 4*u*p := by rw [mul_assoc];exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hu0 hp)
  have h3 : 2 ≤ e (m+4) := by
    by_contra! hlt
    have hh : 2^e (m+4) ≤ 2^1 := Nat.pow_le_pow_right (by decide) (by omega)
    change 4*u*p < _ at h
    omega
  let t := e (m+4)-1
  have he : e (m+4) = t+1 := by unfold t;omega
  have hgap : 2*(u*p) < 2^t := by
    change 4*u*p < _ at h
    rw [he,pow_succ,mul_assoc] at h
    omega
  have ht : 2 ≤ t := by
    have hh : 1 ≤ u*p := Nat.mul_pos hu0 hp
    by_contra! hl
    have : 2^t ≤ 2^1 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let w := (2^t+1)*u
  have hw : w < a (m+4) := by
    have hlt : 1 < 2^t := Nat.one_lt_pow (by omega) (by decide)
    rw [← rep (m+4),he,pow_succ]
    exact Nat.mul_lt_mul_of_pos_right (by omega : 2^t+1 < 2^t*2) hu0
  have hmod : w%4 = u%4 := by
    have hd : 4 ∣ 2^t := pow_dvd_pow 2 ht
    obtain ⟨b,hb⟩ := hd
    unfold w
    rw [hb,add_mul,one_mul,mul_assoc,Nat.mul_add_mod_self_left]
  have ho : Odd w := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hu;omega)
  have hf : IsFibbinary (w*prod m) := by
    have hf0 := win_test m
    rw [show w*prod m = u*p + 2^t*(u*p) by change (2^t+1)*u*p=_;ring]
    exact fib_join hf0 hf0 hgap
  refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr (cheaper ho.pos hw hf),ho⟩,hmod⟩,?_,hw⟩
  have hh : a (m+4) = (2^t*2)*u := by rw [← rep (m+4),he,pow_succ]
  unfold w
  rw [hh]
  nlinarith

/-- Local bound with a cap on earlier actual odd values of the
winner's residue. No cap on earlier even values is required. -/
theorem envelope {m M : ℕ}
    (h : ∀ w ∈ colors m (c (m+4)%4), w ≤ M) :
    a (m+4) ≤ max (2*M) (4 * c (m+4)^2 * prod m) := by
  by_cases he : 4 * c (m+4) * prod m < 2^e (m+4)
  · obtain ⟨w,hw,hl,_⟩ := prior_odd he
    exact le_max_of_le_left (by have := h w hw;omega)
  · apply le_max_of_le_right
    calc
      _ = 2^e (m+4)*c (m+4) := (rep _).symm
      _ ≤ 4*c (m+4)*prod m*c (m+4) := Nat.mul_le_mul_right _ (le_of_not_gt he)
      _ = _ := by ring

end Odd266.Barrier

/-!
# A266191. Order statistics of the odd parts of consecutive products
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
Uses the exact period-three law of #344571 via #400372.
All cardinalities below count actual stages, with multiplicities of products.
-/

namespace Odd266.Barrier
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R1_H1_R1
open OMA.R_oeis_a266191_R1_H1_R1_H1_R1
open Classical

/-- Each counted pair ends just before a winner in the same class. -/
lemma same_color (m : ℕ) : c (m+4)%4 = prod m %4 := by
  have hh := (pattern (m+2)).1
  have hp := residue m
  change c (m+4)%4 = _ at hh
  change prod m %4 = _ at hp
  rw [hh,hp]
  split_ifs <;> omega

lemma winner_in {m N : ℕ} (hn : m < N) :
    c (m+4) ∈ colors N (prod m %4) :=
  Finset.mem_filter.mpr ⟨in_stock (by omega) (by omega),same_color m⟩

/-- Uniform over all prefix lengths, without a time factor. -/
theorem exp_bound {m N M : ℕ} (hn : m < N)
    (hc : ∀ w ∈ colors N (prod m %4), w ≤ M) :
    2^e (m+4) ≤ 4 * M * prod m := by
  have hu := (odd (i := m+4) (by omega)).pos
  have hM := hc _ (winner_in hn)
  have hp := ppos m
  by_cases he : 4*c (m+4)*prod m < 2^e (m+4)
  · obtain ⟨w,hw,hl,_⟩ := prior_odd he
    rw [same_color] at hw
    obtain ⟨hi,hm⟩ := Finset.mem_filter.mp hw
    have hw' := hc w (Finset.mem_filter.mpr ⟨stock_mono hn.le hi,hm⟩)
    have h1 := (Nat.le_mul_of_pos_right (2^e (m+4)) hu).trans_eq (rep _)
    have h2 := Nat.le_mul_of_pos_right (4*M) hp
    omega
  · exact (le_of_not_gt he).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM))

noncomputable def small (N r T : ℕ) :=
  (Finset.range N).filter (fun m => prod m % 4 = r ∧ prod m ≤ T)

/-- Count small products even on an arbitrary subset of the stages,
using only the actual odd values of the corresponding class. -/
theorem distribution (N r M T : ℕ)
    (hc : ∀ w ∈ colors N r, w ≤ M) :
    (small N r T).card ≤ (colors N r).card * (Nat.log 2 (4*M*T)+1) := by
  let J := Nat.log 2 (4*M*T)+1
  have hcard : (small N r T).card ≤ (colors N r ×ˢ Finset.range J).card := by
    apply Finset.card_le_card_of_injOn (fun m => (c (m+4),e (m+4)))
    · intro m hm
      obtain ⟨hm,hr,ht⟩ := Finset.mem_filter.mp hm
      have hn := Finset.mem_range.mp hm
      subst r
      have he := (exp_bound hn hc).trans (Nat.mul_le_mul_left _ ht)
      exact Finset.mem_product.mpr ⟨winner_in hn,Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) he))⟩
    · intro i _ j _ h
      have he : a (i+4) = a (j+4) := (rep _).symm.trans
        ((congrArg (fun p : ℕ × ℕ => 2^p.2*p.1) h).trans (rep _))
      have eq : i+2 = j+2 := injective_shift he
      omega
  rwa [Finset.card_product,Finset.card_range] at hcard

/-- At most M*k stages in the entire indicated phase have normalized
pair product p with 4*M*p < 2^k, uniformly in the time horizon. -/
theorem tail (N r M k : ℕ) (hc : ∀ w ∈ colors N r, w ≤ M) :
    ((Finset.range N).filter (fun i => prod i % 4 = r ∧ 4*M*prod i < 2^k)).card ≤
      (colors N r).card * k := by
  let S := (Finset.range N).filter (fun i => prod i % 4 = r ∧ 4*M*prod i < 2^k)
  have hcard : S.card ≤ (colors N r ×ˢ Finset.range k).card := by
    apply Finset.card_le_card_of_injOn (fun m => (c (m+4),e (m+4)))
    · intro m hm
      obtain ⟨hm,hr,ht⟩ := Finset.mem_filter.mp hm
      have hn := Finset.mem_range.mp hm
      subst r
      have he := (exp_bound hn hc).trans_lt ht
      exact Finset.mem_product.mpr ⟨winner_in hn,Finset.mem_range.mpr
        ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp he)⟩
    · intro i _ j _ h
      have he : a (i+4) = a (j+4) := (rep _).symm.trans
        ((congrArg (fun p : ℕ × ℕ => 2^p.2*p.1) h).trans (rep _))
      have eq : i+2 = j+2 := injective_shift he
      omega
  rwa [Finset.card_product,Finset.card_range] at hcard

lemma palette (N r M : ℕ) (hc : ∀ w ∈ colors N r, w ≤ M) :
    (colors N r).card ≤ M := by
  have hsub : colors N r ⊆ Finset.Icc 1 M := by
    intro x hx
    have ho : Odd x := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    exact Finset.mem_Icc.mpr ⟨ho.pos,hc _ hx⟩
  simpa using Finset.card_le_card hsub

/-- A finite class forces at least N-M*k large products on ANY
collection of N stages of that phase, with no prefix restriction. -/
theorem anywhere (r M k : ℕ) (hc : ∀ m, ∀ w ∈ colors m r, w ≤ M)
    (A : Finset ℕ) (hr : ∀ i ∈ A, prod i %4=r) :
    A.card ≤ M*k + (A.filter (fun i => 2^k ≤ 4*M*prod i)).card := by
  let N := A.sup id + 1
  have hsub : A.filter (fun i => ¬ 2^k ≤ 4*M*prod i) ⊆
      (Finset.range N).filter (fun i => prod i %4=r ∧ 4*M*prod i < 2^k) := by
    intro i hi
    obtain ⟨hi,hl⟩ := Finset.mem_filter.mp hi
    have hb : i ≤ A.sup id := Finset.le_sup (f := id) hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hb),
      hr i hi,lt_of_not_ge hl⟩
  have h := ((Finset.card_le_card hsub).trans (tail N r M k (hc N))).trans
      (Nat.mul_le_mul_right k (palette N r M (hc N)))
  have := Finset.card_filter_add_card_filter_not (s := A) (p := fun i => 2^k ≤ 4*M*prod i)
  omega

end Odd266.Barrier

/-!
# A266191. Multiplying the two class maxima improves record growth

Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
Source https://oeis.org/A266191.
At a fixed prefix suppose D bounds every odd and every product of
two odds in different classes. Then 8 D^3 is a bound at the next
prefix. It only has to be applied if an actual odd term is appended.
-/

namespace Odd266.Barrier
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R1_H1_R1
open OMA.R_oeis_a266191_R1_H1_R1_H1_R1
open Classical

def Mixed (N D : ℕ) : Prop :=
  (1 ≤ D) ∧ (∀ u ∈ inventory N, u ≤ D) ∧
  ∀ u ∈ inventory N, ∀ v ∈ inventory N, u%4 ≠ v%4 → u*v ≤ D

/-- Every valid triple has odd parts from both residue classes. -/
lemma triple_cap {N D m : ℕ} (h : Mixed N D) (hn : m < N) :
    c (m+4) * prod m ≤ D^2 := by
  have h1 := in_stock (m:=N) (i:=m+2) (by omega) (by omega)
  have h2 := in_stock (m:=N) (i:=m+3) (by omega) (by omega)
  have h3 := in_stock (m:=N) (i:=m+4) (by omega) (by omega)
  have hdiff : c (m+4)%4 ≠ c (m+2)%4 ∨ c (m+4)%4 ≠ c (m+3)%4 := by
    have ha := (pattern m).1
    have hb := (pattern m).2
    have hc := (pattern (m+2)).1
    change c (m+2)%4 = _ at ha
    change c (m+3)%4 = _ at hb
    change c (m+4)%4 = _ at hc
    rw [ha,hb,hc]
    split_ifs <;> omega
  have hp : prod m = c (m+2)*c (m+3) := core_mul (positive m) (positive (m+1))
  rw [hp,sq]
  rcases hdiff with hdiff | hdiff
  · rw [← mul_assoc]
    exact Nat.mul_le_mul (h.2.2 _ h3 _ h1 hdiff) (h.2.1 _ h2)
  · rw [mul_comm (c (m+2)),← mul_assoc]
    exact Nat.mul_le_mul (h.2.2 _ h3 _ h2 hdiff) (h.2.1 _ h1)

/-- Each dyadic layer in a prefix is bounded independently of time. -/
theorem layer_cap {N D i : ℕ} (h : Mixed N D) (hi : 1 ≤ i) (hb : i ≤ N+3) :
    2^e i ≤ 4 * D^2 := by
  have h1 := h.1
  have hd : D ≤ D^2 := Nat.le_self_pow (by decide) _
  have hw : 2^e i ≤ a i := (Nat.le_mul_of_pos_right _ (odd hi).pos).trans_eq (rep _)
  by_cases hl : i < 4
  · rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl
    · rw [show a 1 = 1 by rfl] at hw;omega
    · rw [two] at hw;omega
    · rw [three] at hw;omega
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ i by omega)
  by_cases he : 4 * c (m+4) * prod m < 2^e (m+4)
  · obtain ⟨w,hm,hl,_⟩ := prior_odd he
    have := h.2.1 w (stock_mono (show m ≤ N by omega) (Finset.mem_filter.mp hm).1)
    omega
  · rw [mul_assoc] at he
    exact (le_of_not_gt he).trans (Nat.mul_le_mul_left _ (triple_cap h (by omega)))

lemma compatible_color {x m : ℕ} (hx : 0 < x)
    (hf : IsFibbinary (x*(a (m+2)*a (m+3)))) :
    x.divMaxPow 2 % 4 = prod m %4 := by
  have h := core_fib hf
  have ht : 0 < a (m+2)*a (m+3) := Nat.mul_pos (positive m) (positive (m+1))
  rw [core_mul hx ht] at h
  let z := x.divMaxPow 2 * prod m
  have ho : Odd z := (core_odd hx).mul (core_odd ht)
  have he := (fib_bits z).mp h 0
  have h0 := Nat.odd_iff.mp ho
  rw [Nat.testBit_zero,Nat.testBit_eq_decide_div_mod_eq] at he
  simp [h0] at he
  have h4 : z%4 = 1 := by omega
  rw [show z = x.divMaxPow 2 * prod m by rfl,Nat.mul_mod] at h4
  have hx' := Nat.odd_iff.mp (core_odd hx)
  rcases (show x.divMaxPow 2 % 4 = 1 ∨ x.divMaxPow 2 % 4 = 3 by omega) with hh|hh <;>
    rw [hh] at h4 ⊢ <;> omega

/-- There is an actual earlier term of the winner's color whose
double bounds the winner. Maximize only over eligible previous terms. -/
lemma witness (m : ℕ) : ∃ j, 1 ≤ j ∧ j ≤ m+3 ∧
    c j%4 = c (m+4)%4 ∧ a (m+4) ≤ 2 * a j := by
  let T := (terms m).toFinset.filter (fun x =>
    0 < x ∧ IsFibbinary (x*(a (m+2)*a (m+3))))
  have ht : T.Nonempty := by
    cases m with
    | zero =>
      refine ⟨3,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (by simp [terms]),by decide,?_⟩⟩
      rw [two,three]; unfold IsFibbinary;decide
    | succ m =>
      refine ⟨a (m+2),Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
        (from_terms (by omega) (by omega)),positive m,?_⟩⟩
      rw [show a (m+2)*(a (m+1+2)*a (m+1+3)) = a (m+4)*a (m+3)*a (m+2) by ring]
      exact (choice_spec m).2.2
  let x := T.max' ht
  obtain ⟨hx,⟨hp,hf⟩⟩ := Finset.mem_filter.mp (T.max'_mem ht)
  have hh : x ∈ terms m := List.mem_toFinset.mp hx
  have hpos : 0 < x := hp
  have hd : IsFibbinary ((2*x)*(a (m+2)*a (m+3))) := by
    rw [mul_assoc,fib_double]; exact hf
  have hnm : 2*x ∉ terms m := by
    intro hh'
    have hm : 2*x ∈ T := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hh',by omega,hd⟩
    have hle : 2*x ≤ x := Finset.le_max' T _ hm
    omega
  have hle := (winner (by omega : 0 < 2*x) hnm hd).2
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hh
  have hj' : j < m+3 := by rwa [← len]
  have hev : a (j+1) = x := (at_index hj).trans he
  refine ⟨j+1,by omega,by omega,?_,by rwa [hev]⟩
  rw [same_color,c,hev]
  exact compatible_color hpos hf

theorem next_cap {N D : ℕ} (h : Mixed N D) :
    a (N+4) ≤ 8*D^3 ∧
    ∀ v ∈ inventory N, c (N+4)%4 ≠ v%4 → a (N+4)*v ≤ 8*D^3 := by
  obtain ⟨j,hj,hb,he,hl⟩ := witness N
  have hd (t : ℕ) (ht : c j*t ≤ D) : a (N+4)*t ≤ 8*D^3 := by
    calc
      _ ≤ (2*a j)*t := Nat.mul_le_mul_right _ hl
      _ = 2 * (2^e j * (c j * t)) := by rw [← mul_assoc (2^e j),rep,mul_assoc]
      _ ≤ 2 * ((4*D^2)*D) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (layer_cap h hj hb) ht)
      _ = _ := by ring
  have hm := in_stock hj hb
  exact ⟨by simpa using hd 1 (by simpa using h.2.1 _ hm),
    fun v hv hne => hd v (h.2.2 _ hm v hv (by rwa [he]))⟩

end Odd266.Barrier

/-!
# A266191. Counting distinct actual odds by a cubic potential
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
Source https://oeis.org/A266191 .

In a prefix of N+3 terms let K be the number of distinct odd entries.
The product of the two color maxima grows at most cubically whenever
K increases, and is unchanged on all other steps. This yields a
logarithmic lower bound on K without an assumed term-size estimate.
-/

namespace Odd266.Barrier
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R1_H1_R1
open OMA.R_oeis_a266191_R1_H1_R1_H1_R1
open Classical

noncomputable def K (m : ℕ) := (inventory m).card
def capacity (k : ℕ) := 2^(3^k-2)

lemma step_capacity {k : ℕ} (h : 1 ≤ k) :
    8 * (capacity k)^3 ≤ capacity (k+1) := by
  have ht : 3 ≤ 3^k := Nat.pow_le_pow_right (n:=3) (i:=1) (by decide) h
  unfold capacity
  rw [show (8:ℕ) = 2^3 by decide,← pow_mul 2 (3^k-2) 3,← pow_add,pow_succ 3 k]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma start : inventory 0 = {1,3} := by
  ext x
  simp [inventory,terms,Nat.odd_iff]; omega

lemma k_ge (m : ℕ) : 2 ≤ K m := by
  have h := Finset.card_le_card (stock_mono (Nat.zero_le m))
  rw [start] at h
  change _ ≤ (inventory m).card
  simpa using h

lemma enlarge {m D : ℕ} (h : Mixed m D) (ho : Odd (a (m+4))) :
    Mixed (m+1) (8*D^3) := by
  have he : terms (m+1) = terms m ++ [a (m+4)] := by rw [terms,← a_next]
  have hsub : inventory (m+1) ⊆ insert (a (m+4)) (inventory m) := by
    intro u hu
    obtain ⟨hu,hu'⟩ := Finset.mem_filter.mp hu
    rw [List.mem_toFinset,he,List.mem_append,List.mem_singleton] at hu
    rcases hu with h₁|h₁
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h₁,hu'⟩)
    · exact Finset.mem_insert.mpr (.inl h₁)
  have hd : D ≤ 8*D^3 := (Nat.le_self_pow (by decide : 3 ≠ 0) D).trans
    (Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨h1,h2⟩ := next_cap h
  have hc : c (m+4) = a (m+4) := core_unique (e:=0) (by simp) ho
  rw [hc] at h2
  refine ⟨h.1.trans hd,?_,?_⟩
  · intro u hu
    rcases Finset.mem_insert.mp (hsub hu) with he|hu'
    · rwa [he]
    · exact (h.2.1 _ hu').trans hd
  · intro u hu v hv hne
    rcases Finset.mem_insert.mp (hsub hu) with h₁|h₁ <;>
      rcases Finset.mem_insert.mp (hsub hv) with h₂|h₂
    · exact (hne (by rw [h₁,h₂])).elim
    · subst u;exact h2 _ h₂ hne
    · subst v;rw [mul_comm];exact h2 _ h₁ (Ne.symm hne)
    · exact (h.2.2 _ h₁ _ h₂ hne).trans hd

theorem potential (m : ℕ) : Mixed m (capacity (K m)) := by
  induction m with
  | zero =>
    unfold Mixed K capacity
    rw [start]
    norm_num [Finset.forall_mem_insert]
  | succ m ih =>
    have he : terms (m+1) = terms m ++ [a (m+4)] := by rw [terms,← a_next]
    by_cases ho : Odd (a (m+4))
    · have hnew : a (m+4) ∉ inventory m :=
        fun h => (choice_spec m).2.1 (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
      have ha : inventory (m+1) = insert (a (m+4)) (inventory m) := by
        ext x
        simp only [inventory,he,Finset.mem_filter,List.mem_toFinset,List.mem_append,
          List.mem_singleton,Finset.mem_insert]
        by_cases h : x = a (m+4)
        · subst x; simp [ho]
        · simp [h]
      have hk : K (m+1) = K m + 1 := by
        unfold K;rw [ha,Finset.card_insert_of_notMem hnew]
      have hh := enlarge ih ho
      have hl := step_capacity (k:=K m) (by have := k_ge m;omega)
      rw [hk]
      exact ⟨hh.1.trans hl,fun u hu => (hh.2.1 u hu).trans hl,
        fun u hu v hv hne => (hh.2.2 u hu v hv hne).trans hl⟩
    · have ha : inventory (m+1) = inventory m := by
        ext x
        simp only [inventory,he,Finset.mem_filter,List.mem_toFinset,List.mem_append,List.mem_singleton]
        by_cases h : x = a (m+4)
        · subst x;simp [ho]
        · simp [h]
      unfold Mixed K at *
      rwa [ha]

lemma layer_count {m i : ℕ} (hi : 1 ≤ i) (hb : i ≤ m+3) :
    e i < 2 * 3^(K m) := by
  have he := layer_cap (potential m) hi hb
  have hg : 3 ≤ 3^(K m) := Nat.pow_le_pow_right (n:=3) (i:=1) (by decide) (by have := k_ge m;omega)
  unfold capacity at he
  rw [show (4:ℕ) = 2^2 by decide,← pow_mul 2 (3^(K m)-2) 2,← pow_add] at he
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp he
  omega

theorem distinct_odd_lower (m : ℕ) : m+2 ≤ K m * (2 * 3^(K m)) := by
  let T := 2 * 3^(K m)
  have hcard : (Finset.range (m+2)).card ≤ (inventory m ×ˢ Finset.range T).card := by
    apply Finset.card_le_card_of_injOn (fun i => (c (i+2),e (i+2)))
    · intro i hi
      have h := Finset.mem_range.mp hi
      have hl : i+2 ≤ m+3 := by omega
      exact Finset.mem_product.mpr ⟨in_stock (by omega) hl,
        Finset.mem_range.mpr (layer_count (by omega) hl)⟩
    · intro i _ j _ he
      have eq : a (i+2) = a (j+2) := (rep (i+2)).symm.trans
        ((congrArg (fun p : ℕ × ℕ => 2^p.2 * p.1) he).trans (rep _))
      exact injective_shift eq
  rw [Finset.card_range,Finset.card_product,Finset.card_range] at hcard
  exact hcard

theorem log_form (m : ℕ) :
    Nat.log 3 (m+2) ≤ K m + Nat.log 3 (2 * K m) := by
  have hl := Nat.log_mono_right (b:=3) (distinct_odd_lower m)
  have ht : 0 < 2 * K m := by have := k_ge m;omega
  have hlog (j : ℕ) : Nat.log 3 (2*K m * 3^j) = j + Nat.log 3 (2*K m) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,← mul_assoc,Nat.log_mul_base (by decide) (by positivity),ih]
      omega
  rwa [show K m * (2 * 3^(K m)) = 2*K m * 3^(K m) by ring,hlog] at hl

end Odd266.Barrier

/-!
# A266191. How slowly can normalized products grow on a finite class?

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
P_i is the odd part of a(i+2)a(i+3), as in #392646.
The bounds control the count of stages, not just their maximum.
-/

namespace Odd266.Barrier
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R1_H1_R1
open OMA.R_oeis_a266191_R1_H1_R1_H1_R1
open Classical

def Bounded (r M : ℕ) := ∀ N : ℕ, ∀ w ∈ colors N r, w ≤ M

lemma product_mono {r M : ℕ} (h : Bounded r M) (N d : ℕ) :
    (small N r (256^d)).card ≤ M * (Nat.log 2 (4*M) + 8*d + 1) := by
  have hp : Nat.log 2 (4*M*256^d) ≤ Nat.log 2 (4*M) + 8*d := by
    have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (4*M)
    by_cases hz : M = 0
    · simp [hz]
    have hl := Nat.mul_lt_mul_of_pos_right hh (show 0 < 256^d by positivity)
    rw [show (256:ℕ)^d = 2^(8*d) by rw [pow_mul];rfl, ← pow_add] at hl
    have he := Nat.log_lt_of_lt_pow (by positivity : 4*M*2^(8*d) ≠ 0) hl
    rw [show (256:ℕ)^d = 2^(8*d) by rw [pow_mul];rfl]
    omega
  exact (distribution N r M _ (h N)).trans (Nat.mul_le_mul (palette N r M (h N)) (by omega))

/-- Even a superlinear number of small-product stages in d, with a
completely arbitrary time horizon, precludes a finite odd inventory of
the target color. No exponential supply hypothesis is needed. -/
theorem unbounded_color {r : ℕ}
    (h : ∀ C : ℕ, ∃ N d : ℕ, C*(d+1) < (small N r (256^d)).card) :
    ∀ M : ℕ, ∃ i : ℕ, 1 ≤ i ∧ Odd (a i) ∧ a i%4 = r ∧ M < a i := by
  intro M
  by_contra! hn
  have hcap : Bounded r M := by
    intro N w hw
    obtain ⟨hm,hr⟩ := Finset.mem_filter.mp hw
    obtain ⟨hm,ho⟩ := Finset.mem_filter.mp hm
    obtain ⟨i,hi,rfl⟩ := occurs (List.mem_toFinset.mp hm)
    exact hn i hi ho hr
  obtain ⟨N,d,hd⟩ := h (M*(Nat.log 2 (4*M)+9))
  have hle : Nat.log 2 (4*M)+8*d+1 ≤ (Nat.log 2 (4*M)+9)*(d+1) := by
    rw [mul_add,mul_one,add_mul]
    omega
  exact hd.not_ge ((product_mono hcap N d).trans
    ((Nat.mul_le_mul_left M hle).trans_eq (mul_assoc _ _ _).symm))

/-- In every set of at least 2Mk tests of the given class, at least
half meet the exponential lower bound 2^k/(4M). -/
theorem median {r M : ℕ} (h : Bounded r M)
    (A : Finset ℕ) (hr : ∀ i ∈ A, prod i %4=r) (k : ℕ) (hk : 2*(M*k) ≤ A.card) :
    A.card ≤ 2 * (A.filter (fun i => 2^k ≤ 4*M*prod i)).card := by
  have := anywhere r M k h A hr
  omega

/-- Corresponding lower bound on the total logarithmic size.
This applies to disjoint or highly separated observation times alike. -/
theorem log_mass {r M : ℕ} (h : Bounded r M)
    (A : Finset ℕ) (hr : ∀ i ∈ A, prod i %4=r) (k : ℕ) :
    (A.card - M*k) * k ≤ ∑ i ∈ A, Nat.log 2 (4*M*prod i) := by
  let F := A.filter (fun i => 2^k ≤ 4*M*prod i)
  have ht : A.card ≤ M*k+F.card := anywhere r M k h A hr
  calc
    _ ≤ F.card * k := Nat.mul_le_mul_right _ (by omega)
    _ = ∑ _i ∈ F, k := by simp
    _ ≤ ∑ i ∈ F, Nat.log 2 (4*M*prod i) := by
      apply Finset.sum_le_sum
      intro i hi
      exact Nat.le_log_of_pow_le (by decide) (Finset.mem_filter.mp hi).2
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

end Odd266.Barrier

#print axioms Odd266.Barrier.rep
#print axioms Odd266.Barrier.posit
#print axioms Odd266.Barrier.odd
#print axioms Odd266.Barrier.ppos
#print axioms Odd266.Barrier.from_terms
#print axioms Odd266.Barrier.in_stock
#print axioms Odd266.Barrier.stock_mono
#print axioms Odd266.Barrier.plain_test
#print axioms Odd266.Barrier.win_test
#print axioms Odd266.Barrier.cheaper
#print axioms Odd266.Barrier.prior_odd
#print axioms Odd266.Barrier.envelope
#print axioms Odd266.Barrier.same_color
#print axioms Odd266.Barrier.winner_in
#print axioms Odd266.Barrier.exp_bound
#print axioms Odd266.Barrier.distribution
#print axioms Odd266.Barrier.tail
#print axioms Odd266.Barrier.palette
#print axioms Odd266.Barrier.anywhere
#print axioms Odd266.Barrier.triple_cap
#print axioms Odd266.Barrier.layer_cap
#print axioms Odd266.Barrier.compatible_color
#print axioms Odd266.Barrier.witness
#print axioms Odd266.Barrier.next_cap
#print axioms Odd266.Barrier.step_capacity
#print axioms Odd266.Barrier.start
#print axioms Odd266.Barrier.k_ge
#print axioms Odd266.Barrier.enlarge
#print axioms Odd266.Barrier.potential
#print axioms Odd266.Barrier.layer_count
#print axioms Odd266.Barrier.distinct_odd_lower
#print axioms Odd266.Barrier.log_form
#print axioms Odd266.Barrier.product_mono
#print axioms Odd266.Barrier.unbounded_color
#print axioms Odd266.Barrier.median
#print axioms Odd266.Barrier.log_mass
