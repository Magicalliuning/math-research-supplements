import ShiftTwoCore
import ShiftTwoFill

/-!
Budget repair (`zero_budget` and `parity`) for `Shift-by-2` (`2K ≤ n`, `3n < c ≤ 4n`).
Uses only `ShiftTwoCore` and `ShiftTwoFill` for fast compilation.

Key exact identities (`c = 3 * n + b`, `s = n + b`, `t1 = c - n = 2 * n + b`):
- `weightP 1 X + n = X.sum + X.card + n`
- `2 * (weightP 1 X - t1) = deltaP s X - unitsP 2 c X` (for `s ≤ X.sum`, `weightP 2 X ≤ c`)
- `totalExcess1 - totalDeficit1 = y 0 - y 2`
- Therefore `totalExcess1 > y 0 ↔ totalDeficit1 > y 2`!
- For ALL `K = k + 2 ≤ 11` (`2 * K ≤ n`, `3 * n < c`), `m ≤ y 1`, so parity holds trivially!
-/
namespace ShiftTwo
open Finset OMA.S_finance_monotone_count_vector_blocks

section ZeroBudget

/-- Excess of `weightP 1 B` above `c - n` (the zero-budget charge of row `B`). -/
def exc1 (c n : ℕ) (B : Bag) : ℕ := weightP 1 B - (c - n)

/-- Deficit of `weightP 1 B` below `c - n`. -/
def def1 (c n : ℕ) (B : Bag) : ℕ := (c - n) - weightP 1 B

def totalExc1 (c n : ℕ) (P : Pool) : ℕ := (P.map (exc1 c n)).sum
def totalDef1 (c n : ℕ) (P : Pool) : ℕ := (P.map (def1 c n)).sum

lemma totalExc1_cons (c n : ℕ) (B : Bag) (P : Pool) :
    totalExc1 c n (B ::ₘ P) = exc1 c n B + totalExc1 c n P := by
  simp [totalExc1]

lemma totalDef1_cons (c n : ℕ) (B : Bag) (P : Pool) :
    totalDef1 c n (B ::ₘ P) = def1 c n B + totalDef1 c n P := by
  simp [totalDef1]

/-- A pool admissible for zero-budget minimization: legal `p = 2` and every `B.sum ≥ s`. -/
def GoodTwo (c s : ℕ) (B : Bag) : Prop := LegalP 2 c B ∧ s ≤ B.sum

structure BestExc1 (c n s : ℕ) (P : Pool) : Prop where
  ok : ∀ B ∈ P, GoodTwo c s B
  best : ∀ Q : Pool, Q.card = P.card → Q.sum = P.sum →
    (∀ B ∈ Q, GoodTwo c s B) → totalExc1 c n P ≤ totalExc1 c n Q

/-- Existence of a `totalExc1` minimizer preserving cardinality, union, and `GoodTwo`. -/
lemma minimizeExc1 {c n s : ℕ} (R : Pool) (ok : ∀ B ∈ R, GoodTwo c s B) :
    ∃ P : Pool, P.card = R.card ∧ P.sum = R.sum ∧ BestExc1 c n s P := by
  let S : Set ℕ := { v | ∃ P : Pool, P.card = R.card ∧ P.sum = R.sum ∧
    (∀ B ∈ P, GoodTwo c s B) ∧ totalExc1 c n P = v }
  have hne : S.Nonempty := ⟨totalExc1 c n R, R, rfl, rfl, ok, rfl⟩
  classical
  have hmem : Nat.find hne ∈ S := Nat.find_spec hne
  obtain ⟨P, hcard, hsum, hok, hval⟩ := hmem
  refine ⟨P, hcard, hsum, hok, fun Q hQc hQs hQo => ?_⟩
  rw [hval]
  exact Nat.find_min' hne ⟨Q, hQc.trans hcard, hQs.trans hsum, hQo, rfl⟩

/-- Exact row identity connecting `weightP 1`, `deltaP`, and `unitsP 2`. -/
lemma row_w1_diff {n b c s : ℕ} {B : Bag} (_hc : c = 3 * n + b) (_hs : s = n + b)
    (_leg : LegalP 2 c B) (_ge : s ≤ B.sum) :
    2 * weightP 1 B + unitsP 2 c B = 2 * (c - n) + (B.sum - s) := by
  have hcap := _leg.cap
  unfold unitsP weightP at *
  rw [_hc, _hs] at *
  omega

/-- Exact global balance: `totalExc1 + y 2 = totalDef1 + y 0`! -/
lemma totalExc1_balance {k m n b c s : ℕ} {P : Pool} (y : ℕ → ℕ)
    (hc : c = 3 * n + b) (hs : s = n + b)
    (mass : ∑ v ∈ range (k + 2 + 1), y v = n * m)
    (wt : ∑ v ∈ range (k + 2 + 1), v * y v = c * m)
    (hm : P.card = m) (hsum : P.sum = bandP 2 k y) :
    totalExc1 c n P + y 2 = totalDef1 c n P + y 0 := by
  have hsplit : k + 2 + 1 = 2 + k + 1 := by omega
  rw [hsplit] at mass wt
  have ⟨hS, hC, _⟩ := momentsP (p := 2) (k := k) (m := m) y (by omega : s + 2 * n = c) mass wt
  simp only [sum_range_succ, sum_range_zero, zero_add] at hS hC
  have hrow : ∀ Q : Pool,
      (Q.map (exc1 c n)).sum + Q.card * (c - n) =
      (Q.map (def1 c n)).sum + Q.sum.sum + Q.sum.card := by
    intro Q
    induction Q using Multiset.induction_on with
    | empty => simp
    | cons B Q ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.sum_add,
        Multiset.card_add]
      rw [Nat.add_mul, one_mul]
      unfold exc1 def1 weightP at ih ⊢
      omega
  have hbal := hrow P
  rw [hm, hsum] at hbal
  unfold totalExc1 totalDef1
  have hcm : m * (c - n) = m * (2 * n + b) := by congr 1; omega
  have hS_eq : (bandP 2 k y).sum = s * m + (2 * y 0 + y 1) := by
    simpa using hS
  rw [hcm, hS_eq, hs] at hbal
  nlinarith only [hbal, hC]

/-- Equivalent form: `totalExc1 > y 0 ↔ totalDef1 > y 2`. -/
lemma totalExc1_gt_iff_def1_gt {k m n b c s : ℕ} {P : Pool} (y : ℕ → ℕ)
    (hc : c = 3 * n + b) (hs : s = n + b)
    (mass : ∑ v ∈ range (k + 2 + 1), y v = n * m)
    (wt : ∑ v ∈ range (k + 2 + 1), v * y v = c * m)
    (hm : P.card = m) (hsum : P.sum = bandP 2 k y) :
    y 0 < totalExc1 c n P ↔ y 2 < totalDef1 c n P := by
  have hbal := totalExc1_balance y hc hs mass wt hm hsum
  omega

/-- Generic two-row exchange contradicting `BestExc1`. -/
lemma swap_exc1 {c n s : ℕ} {P : Pool} {A B S T U V : Bag}
    (h : BestExc1 c n s P) (hA : A ∈ P) (hB : B ∈ P) (hne : A ≠ B)
    (eA : A = S + U) (eB : B = T + V)
    (gA : GoodTwo c s (T + U)) (gB : GoodTwo c s (S + V))
    (imp : exc1 c n (T + U) + exc1 c n (S + V) < exc1 c n A + exc1 c n B) : False := by
  obtain ⟨R1, e1⟩ := Multiset.exists_cons_of_mem hA
  rw [e1, Multiset.mem_cons] at hB
  obtain ⟨R2, e2⟩ := Multiset.exists_cons_of_mem (hB.resolve_left hne.symm)
  have pool : P = A ::ₘ B ::ₘ R2 := by rw [e1, e2]
  let Q : Pool := (T + U) ::ₘ (S + V) ::ₘ R2
  have hcard : Q.card = P.card := by simp [Q, pool]
  have hsum : Q.sum = P.sum := by
    simp only [Q, pool, Multiset.sum_cons, eA, eB]
    ac_rfl
  have hok : ∀ X ∈ Q, GoodTwo c s X := by
    intro X hX
    rcases Multiset.mem_cons.mp hX with rfl | hX
    · exact gA
    rcases Multiset.mem_cons.mp hX with rfl | hX
    · exact gB
    · exact h.ok X (by rw [pool]; simp [hX])
  have hle := h.best Q hcard hsum hok
  simp only [Q, pool, totalExc1_cons] at hle
  omega

/-- Rule (1): Direct drop `x ∈ A → B` strictly lowers `totalExc1`. -/
lemma no_exc1_drop {c n s : ℕ} {P : Pool} {A B : Bag}
    (h : BestExc1 c n s P) (hA : A ∈ P) (hB : B ∈ P) (hne : A ≠ B)
    (hAex : c - n < weightP 1 A) (hBdf : weightP 1 B < c - n)
    {x : ℕ} (hx : x ∈ A) (hAkeep : s + x ≤ A.sum)
    (hBfit : x + 2 ≤ unitsP 2 c B)
    (hgap : x + 1 < (weightP 1 A - (c - n)) + ((c - n) - weightP 1 B)) : False := by
  obtain ⟨U, eA⟩ := Multiset.exists_cons_of_mem hx
  have gA := h.ok A hA; have gB := h.ok B hB
  have posA := gA.1.pos; rw [eA, pos_cons] at posA
  have capA := gA.1.cap; rw [eA, weightP_cons] at capA
  have capB := gB.1.cap
  unfold unitsP at hBfit
  refine swap_exc1 h hA hB hne (S := {x}) (T := 0) (U := U) (V := B)
    (by rw [eA, Multiset.singleton_add]) (by simp)
    ⟨⟨by simpa using posA.2, by simp; omega⟩,
      by rw [zero_add]; rw [eA, Multiset.sum_cons] at hAkeep; omega⟩
    ⟨⟨by rw [Multiset.singleton_add, pos_cons]; exact ⟨posA.1, gB.1.pos⟩,
        by rw [Multiset.singleton_add, weightP_cons]; omega⟩,
      by rw [Multiset.singleton_add, Multiset.sum_cons]; have := gB.2; omega⟩ ?_
  unfold exc1
  rw [zero_add, Multiset.singleton_add, weightP_cons]
  rw [eA, weightP_cons] at hAex hgap ⊢
  omega

/-- Rule (2): 1-for-1 swap `x ∈ A ↔ y ∈ B` (`y < x`) strictly lowers `totalExc1`.
In particular, adjacent swaps (`x - y = 1`) are ALWAYS legal and strictly lower `totalExc1`! -/
lemma no_exc1_swap1 {c n s : ℕ} {P : Pool} {A B : Bag}
    (h : BestExc1 c n s P) (hA : A ∈ P) (hB : B ∈ P) (hne : A ≠ B)
    (hAex : c - n < weightP 1 A) (hBdf : weightP 1 B < c - n)
    {x y : ℕ} (hx : x ∈ A) (hy : y ∈ B) (hyx : y < x)
    (hAkeep : s + (x - y) ≤ A.sum) (hBfit : x - y ≤ unitsP 2 c B)
    (hgap : x - y < (weightP 1 A - (c - n)) + ((c - n) - weightP 1 B)) : False := by
  obtain ⟨U, eA⟩ := Multiset.exists_cons_of_mem hx
  obtain ⟨V, eB⟩ := Multiset.exists_cons_of_mem hy
  have gA := h.ok A hA; have gB := h.ok B hB
  have posA := gA.1.pos; rw [eA, pos_cons] at posA
  have posB := gB.1.pos; rw [eB, pos_cons] at posB
  have capA := gA.1.cap; rw [eA, weightP_cons] at capA
  have capB := gB.1.cap; rw [eB, weightP_cons] at capB
  unfold unitsP at hBfit; rw [eB, weightP_cons] at hBfit
  refine swap_exc1 h hA hB hne (S := {x}) (T := {y}) (U := U) (V := V)
    (by rw [eA, Multiset.singleton_add]) (by rw [eB, Multiset.singleton_add])
    ⟨⟨by rw [Multiset.singleton_add, pos_cons]; exact ⟨posB.1, posA.2⟩,
        by rw [Multiset.singleton_add, weightP_cons]; omega⟩,
      by rw [Multiset.singleton_add, Multiset.sum_cons]; rw [eA, Multiset.sum_cons] at hAkeep; omega⟩
    ⟨⟨by rw [Multiset.singleton_add, pos_cons]; exact ⟨posA.1, posB.2⟩,
        by rw [Multiset.singleton_add, weightP_cons]; omega⟩,
      by rw [Multiset.singleton_add, Multiset.sum_cons]; have := gB.2; rw [eB, Multiset.sum_cons] at this; omega⟩ ?_
  unfold exc1
  simp only [Multiset.singleton_add, weightP_cons]
  rw [eA, weightP_cons] at hAex hgap ⊢
  rw [eB, weightP_cons] at hBdf hgap ⊢
  omega

/-- Rule (3): `{x, y} ⊆ A ↔ {x + y} ⊆ B` (unconditionally legal when `B` is deficit, `u_B ≥ 2`!). -/
lemma no_exc1_pair_to_one {c n s : ℕ} {P : Pool} {A B : Bag}
    (h : BestExc1 c n s P) (hA : A ∈ P) (hB : B ∈ P) (hne : A ≠ B)
    (hAex : c - n < weightP 1 A) (hBdf : weightP 1 B < c - n)
    (huB : 2 ≤ unitsP 2 c B)
    {x y : ℕ} {U : Bag} (eA : A = x ::ₘ y ::ₘ U) (hxy : x + y ∈ B) : False := by
  obtain ⟨V, eB⟩ := Multiset.exists_cons_of_mem hxy
  have gA := h.ok A hA; have gB := h.ok B hB
  have posA := gA.1.pos; rw [eA, pos_cons, pos_cons] at posA
  have posB := gB.1.pos; rw [eB, pos_cons] at posB
  have capA := gA.1.cap; rw [eA, weightP_cons, weightP_cons] at capA
  have capB := gB.1.cap; rw [eB, weightP_cons] at capB
  unfold unitsP at huB; rw [eB, weightP_cons] at huB
  refine swap_exc1 h hA hB hne (S := x ::ₘ {y}) (T := {x + y}) (U := U) (V := V)
    (by rw [eA]; simp) (by rw [eB, Multiset.singleton_add])
    ⟨⟨by rw [Multiset.singleton_add, pos_cons]; exact ⟨by omega, posA.2.2⟩,
        by rw [Multiset.singleton_add, weightP_cons]; omega⟩,
      by rw [Multiset.singleton_add, Multiset.sum_cons]; have := gA.2; rw [eA, Multiset.sum_cons, Multiset.sum_cons] at this; omega⟩
    ⟨⟨by simp only [← Multiset.singleton_add, pos_add]; exact ⟨⟨by intro t ht; simp at ht; subst ht; exact posA.1, by intro t ht; simp at ht; subst ht; exact posA.2.1⟩, posB.2⟩,
        by simp only [← Multiset.singleton_add, weightP_add]; simp only [weightP, Multiset.sum_singleton, Multiset.card_singleton]; unfold weightP at capA capB huB; omega⟩,
      by simp only [← Multiset.singleton_add, Multiset.sum_add, Multiset.sum_singleton]
         have := gB.2; rw [eB, Multiset.sum_cons] at this; omega⟩ ?_
  unfold exc1
  simp only [← Multiset.singleton_add, weightP_add]
  rw [eA, weightP_cons, weightP_cons] at hAex ⊢
  rw [eB, weightP_cons] at hBdf ⊢
  simp [weightP] at *
  omega

/-- Rule (4): `{y + z + 2} ⊆ A ↔ {y, z} ⊆ B` (zero `u_A`, zero `u_B`, only `δ_A ≥ 2` needed!). -/
lemma no_exc1_one_to_pair {c n s : ℕ} {P : Pool} {A B : Bag}
    (h : BestExc1 c n s P) (hA : A ∈ P) (hB : B ∈ P) (hne : A ≠ B)
    (hAex : c - n < weightP 1 A) (hBdf : weightP 1 B < c - n)
    (hA2 : s + 2 ≤ A.sum)
    {y z : ℕ} {V : Bag} (hx : y + z + 2 ∈ A) (eB : B = y ::ₘ z ::ₘ V) : False := by
  obtain ⟨U, eA⟩ := Multiset.exists_cons_of_mem hx
  have gA := h.ok A hA; have gB := h.ok B hB
  have posA := gA.1.pos; rw [eA, pos_cons] at posA
  have posB := gB.1.pos; rw [eB, pos_cons, pos_cons] at posB
  have capA := gA.1.cap; rw [eA, weightP_cons] at capA
  have capB := gB.1.cap; rw [eB, weightP_cons, weightP_cons] at capB
  refine swap_exc1 h hA hB hne (S := {y + z + 2}) (T := y ::ₘ {z}) (U := U) (V := V)
    (by rw [eA, Multiset.singleton_add]) (by rw [eB]; simp)
    ⟨⟨by simp only [← Multiset.singleton_add, pos_add]; exact ⟨⟨by intro t ht; simp at ht; subst ht; exact posB.1, by intro t ht; simp at ht; subst ht; exact posB.2.1⟩, posA.2⟩,
        by simp only [← Multiset.singleton_add, weightP_add]; unfold weightP at *; simp at *; omega⟩,
      by simp only [← Multiset.singleton_add, Multiset.sum_add, Multiset.sum_singleton]
         rw [eA, Multiset.sum_cons] at hA2; omega⟩
    ⟨⟨by rw [Multiset.singleton_add, pos_cons]; exact ⟨by omega, posB.2.2⟩,
        by rw [Multiset.singleton_add, weightP_cons]; omega⟩,
      by rw [Multiset.singleton_add, Multiset.sum_cons]; have := gB.2; rw [eB, Multiset.sum_cons, Multiset.sum_cons] at this; omega⟩ ?_
  unfold exc1
  simp only [← Multiset.singleton_add, weightP_add]
  rw [eA, weightP_cons] at hAex ⊢
  rw [eB, weightP_cons, weightP_cons] at hBdf ⊢
  simp [weightP] at *
  omega

/-- Rule (5): `{x, y} ⊆ A ↔ {z, w} ⊆ B` with `x + y = z + w + 1` (only `δ_A ≥ 1, u_B ≥ 1`!). -/
lemma no_exc1_pair_to_pair {c n s : ℕ} {P : Pool} {A B : Bag}
    (h : BestExc1 c n s P) (hA : A ∈ P) (hB : B ∈ P) (hne : A ≠ B)
    (hAex : c - n < weightP 1 A) (hBdf : weightP 1 B < c - n)
    (hA1 : s + 1 ≤ A.sum) (huB : 1 ≤ unitsP 2 c B)
    {x y z w : ℕ} {U V : Bag} (eA : A = x ::ₘ y ::ₘ U) (eB : B = z ::ₘ w ::ₘ V)
    (heq : x + y = z + w + 1) : False := by
  have gA := h.ok A hA; have gB := h.ok B hB
  have posA := gA.1.pos; rw [eA, pos_cons, pos_cons] at posA
  have posB := gB.1.pos; rw [eB, pos_cons, pos_cons] at posB
  have capA := gA.1.cap; rw [eA, weightP_cons, weightP_cons] at capA
  have capB := gB.1.cap; rw [eB, weightP_cons, weightP_cons] at capB
  unfold unitsP at huB; rw [eB, weightP_cons, weightP_cons] at huB
  refine swap_exc1 h hA hB hne (S := x ::ₘ {y}) (T := z ::ₘ {w}) (U := U) (V := V)
    (by rw [eA]; simp) (by rw [eB]; simp)
    ⟨⟨by simp only [← Multiset.singleton_add, pos_add]; exact ⟨⟨by intro t ht; simp at ht; subst ht; exact posB.1, by intro t ht; simp at ht; subst ht; exact posB.2.1⟩, posA.2.2⟩,
        by simp only [← Multiset.singleton_add, weightP_add]; unfold weightP at *; simp at *; omega⟩,
      by simp only [← Multiset.singleton_add, Multiset.sum_add, Multiset.sum_singleton]
         rw [eA, Multiset.sum_cons, Multiset.sum_cons] at hA1; omega⟩
    ⟨⟨by simp only [← Multiset.singleton_add, pos_add]; exact ⟨⟨by intro t ht; simp at ht; subst ht; exact posA.1, by intro t ht; simp at ht; subst ht; exact posA.2.1⟩, posB.2.2⟩,
        by simp only [← Multiset.singleton_add, weightP_add]; unfold weightP at *; simp at *; omega⟩,
      by simp only [← Multiset.singleton_add, Multiset.sum_add, Multiset.sum_singleton]
         have := gB.2; rw [eB, Multiset.sum_cons, Multiset.sum_cons] at this; omega⟩ ?_
  unfold exc1
  simp only [← Multiset.singleton_add, weightP_add]
  rw [eA, weightP_cons, weightP_cons] at hAex ⊢
  rw [eB, weightP_cons, weightP_cons] at hBdf ⊢
  simp [weightP] at *
  omega

end ZeroBudget

section ParityTrivial

/-- For ALL `K = k + 2 ≤ 11` with `2 * K ≤ n`, `3 * n < c`, and `y` nonincreasing on `0..K`,
we have `m ≤ y 1`, so the parity condition `(P.map (fun B => deltaP s B % 2)).sum ≤ y 1` holds trivially! -/
lemma m_le_y1_of_K_le_11 {k m n c : ℕ} (y : ℕ → ℕ)
    (hK : k + 2 ≤ 11) (h2K : 2 * (k + 2) ≤ n) (hc : 3 * n < c)
    (hy : ∀ v, v < k + 2 → y (v + 1) ≤ y v)
    (wt : ∑ v ∈ range (k + 2 + 1), v * y v = c * m) :
    m ≤ y 1 := by
  have down : ∀ v, 1 ≤ v → v ≤ k + 2 → y v ≤ y 1 := by
    intro v hv1 hvk
    induction v, hv1 using Nat.le_induction with
    | base => exact le_rfl
    | succ v hv ih => exact (hy v (by omega)).trans (ih (by omega))
  have hwt_le : ∑ v ∈ range (k + 2 + 1), v * y v ≤
      (∑ v ∈ range (k + 2 + 1), v) * y 1 := by
    rw [sum_mul]
    refine sum_le_sum fun v hv => ?_
    have hvk : v ≤ k + 2 := Nat.lt_succ_iff.mp (mem_range.mp hv)
    by_cases hv0 : v = 0
    · subst hv0; simp
    · exact Nat.mul_le_mul_left v (down v (by omega) hvk)
  rw [wt] at hwt_le
  have htri : 2 * ∑ v ∈ range (k + 2 + 1), v = (k + 2) * (k + 3) := by
    have := sum_range_id_mul_two (k + 2 + 1)
    have h1 : (∑ i ∈ range (k + 2 + 1), i) * 2 = (k + 2 + 1) * (k + 2) := by
      simpa [Nat.add_sub_cancel] using this
    linarith
  have hprod : (k + 2) * (k + 3) ≤ 2 * c := by
    nlinarith only [hK, h2K, hc]
  nlinarith only [hwt_le, htri, hprod]

/-- Parity budget is trivially satisfied whenever `m ≤ y 1`. -/
lemma parity_trivial_of_m_le_y1 {m s : ℕ} {P : Pool} {y : ℕ → ℕ}
    (hm : P.card = m) (hle : m ≤ y 1) :
    (P.map (fun B => deltaP s B % 2)).sum ≤ y 1 := by
  have hstep : ∀ Q : Pool, (Q.map (fun B => deltaP s B % 2)).sum ≤ Q.card := by
    intro Q
    induction Q using Multiset.induction_on with
    | empty => simp
    | cons B Q ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
      omega
  exact (hstep P).trans (hm.le.trans hle)

end ParityTrivial

section ZeroBudgetProof

/-- Exact row cardinality / slack / excess identities for `GoodTwo` rows. -/
lemma row_identities_two {n b c s : ℕ} {B : Bag}
    (hc : c = 3 * n + b) (hs : s = n + b) (leg : LegalP 2 c B) (ge : s ≤ B.sum) :
    2 * B.card + unitsP 2 c B + deltaP s B = 2 * n ∧
    (c - n < weightP 1 B →
      B.card + exc1 c n B + unitsP 2 c B = n ∧
      deltaP s B = 2 * exc1 c n B + unitsP 2 c B) ∧
    (weightP 1 B < c - n →
      B.card + def1 c n B + deltaP s B = n ∧
      unitsP 2 c B = 2 * def1 c n B + deltaP s B) := by
  have hcap := leg.cap
  unfold unitsP deltaP exc1 def1 weightP at *
  rw [hc, hs] at *
  refine ⟨by omega, fun h1 => ⟨by omega, by omega⟩, fun h2 => ⟨by omega, by omega⟩⟩

/-- Generic 1-for-subbag swap `{x} ⊆ A ↔ T ⊆ B` contradicting `BestExc1`. -/
lemma no_exc1_swap_subbag {c n s : ℕ} {P : Pool} {A B T V : Bag} {x : ℕ}
    (h : BestExc1 c n s P) (hA : A ∈ P) (hB : B ∈ P) (hne : A ≠ B)
    (hAex : c - n < weightP 1 A) (hBdf : weightP 1 B < c - n)
    (hx : x ∈ A) (eB : B = T + V)
    (hAkeep : s + x ≤ A.sum)
    (hTwt2 : weightP 2 T ≤ x + 2)
    (hBfit : x + 2 ≤ weightP 2 T + unitsP 2 c B)
    (hTwt1 : weightP 1 T < x + 1)
    (hgap : x + 1 - weightP 1 T < exc1 c n A + def1 c n B) : False := by
  obtain ⟨U, eA⟩ := Multiset.exists_cons_of_mem hx
  have gA := h.ok A hA; have gB := h.ok B hB
  have posA := gA.1.pos; rw [eA, pos_cons] at posA
  have posB := gB.1.pos; rw [eB, pos_add] at posB
  have capA := gA.1.cap; rw [eA, weightP_cons] at capA
  have capB := gB.1.cap; rw [eB, weightP_add] at capB
  unfold unitsP at hBfit; rw [eB, weightP_add] at hBfit
  have hTsum_le : T.sum ≤ x := by
    by_cases hT0 : T.card = 0
    · have := Multiset.card_eq_zero.mp hT0; subst this; simp
    · unfold weightP at hTwt2; omega
  refine swap_exc1 h hA hB hne (S := {x}) (T := T) (U := U) (V := V)
    (by rw [eA, Multiset.singleton_add]) eB
    ⟨⟨pos_add.mpr ⟨posB.1, posA.2⟩, by rw [weightP_add]; omega⟩,
      by rw [Multiset.sum_add]; rw [eA, Multiset.sum_cons] at hAkeep; omega⟩
    ⟨⟨by rw [Multiset.singleton_add, pos_cons]; exact ⟨posA.1, posB.2⟩,
        by rw [Multiset.singleton_add, weightP_cons]; omega⟩,
      by rw [Multiset.singleton_add, Multiset.sum_cons]
         have := gB.2; rw [eB, Multiset.sum_add] at this; omega⟩ ?_
  unfold exc1 def1 at hgap
  unfold exc1
  rw [weightP_add, Multiset.singleton_add, weightP_cons]
  rw [eA, weightP_cons] at hAex hgap ⊢
  rw [eB, weightP_add] at hBdf hgap ⊢
  omega

/-- Greedy subbag selector by `weightP 2`: if every element of `X` has `y + 2 ≤ W + 1`
and `L ≤ weightP 2 X`, then some subbag `T ⊆ X` has `L ≤ weightP 2 T ≤ L + W`. -/
lemma greedy_subbag_wt2 {X : Bag} {L W : ℕ}
    (hstep : ∀ y ∈ X, y + 2 ≤ W + 1) (hsum : L ≤ weightP 2 X) :
    ∃ T V : Bag, X = T + V ∧ L ≤ weightP 2 T ∧ weightP 2 T ≤ L + W := by
  induction X using Multiset.induction_on with
  | empty =>
    simp only [weightP_zero, Nat.le_zero] at hsum
    exact ⟨0, 0, by simp, by simp [hsum], by simp⟩
  | cons a R ih =>
    by_cases hR : L ≤ weightP 2 R
    · obtain ⟨T, V, eR, hlo, hhi⟩ := ih (fun y hy => hstep y (by simp [hy])) hR
      exact ⟨T, a ::ₘ V, by rw [eR, Multiset.add_cons], hlo, hhi⟩
    · have ha := hstep a (by simp)
      rw [weightP_cons] at hsum
      refine ⟨a ::ₘ R, 0, by simp, ?_, ?_⟩
      · rw [weightP_cons]; omega
      · rw [weightP_cons]; omega

/-- Global `unitsP 2` sum identity splitting into deficit rows `D` and non-deficit rows `P \ D`. -/
lemma units_deficit_identity {k m n b c s : ℕ} {P : Pool} (y : ℕ → ℕ)
    (hc : c = 3 * n + b) (hs : s = n + b)
    (mass : ∑ v ∈ range (2 + k + 1), y v = n * m)
    (wt : ∑ v ∈ range (2 + k + 1), v * y v = c * m)
    (hm : P.card = m) (hsum : P.sum = bandP 2 k y)
    (ok : ∀ B ∈ P, GoodTwo c s B) :
    2 * totalDef1 c n P +
      ((P.filter (fun B => weightP 1 B < c - n)).map (deltaP s)).sum +
      ((P.filter (fun B => ¬ weightP 1 B < c - n)).map (unitsP 2 c)).sum =
    y 1 + 2 * y 2 := by
  have htot := total_unitsP (p := 2) (c := c) (P := P) (fun B hB => (ok B hB).1)
  have ⟨_, _, hW2⟩ := momentsP (p := 2) (k := k) (m := m) y (by omega : s + 2 * n = c) mass wt
  simp only [sum_range_succ, sum_range_zero, zero_add] at hW2
  rw [hm, hsum] at htot
  have hU : (P.map (unitsP 2 c)).sum = y 1 + 2 * y 2 := by omega
  have hsplit : ∀ Q : Pool, (∀ B ∈ Q, GoodTwo c s B) →
      (Q.map (unitsP 2 c)).sum =
      2 * totalDef1 c n Q +
        ((Q.filter (fun B => weightP 1 B < c - n)).map (deltaP s)).sum +
        ((Q.filter (fun B => ¬ weightP 1 B < c - n)).map (unitsP 2 c)).sum := by
    intro Q hQ
    induction Q using Multiset.induction_on with
    | empty => simp [totalDef1]
    | cons B Q ih =>
      have gB := hQ B (by simp)
      have hih := ih (fun X hX => hQ X (by simp [hX]))
      have ⟨_, _, hdef⟩ := row_identities_two hc hs gB.1 gB.2
      rw [Multiset.map_cons, Multiset.sum_cons, totalDef1_cons]
      by_cases hlt : weightP 1 B < c - n
      · rw [Multiset.filter_cons_of_pos (p := fun B => weightP 1 B < c - n) Q hlt,
          Multiset.filter_cons_of_neg (p := fun B => ¬ weightP 1 B < c - n) Q (not_not.mpr hlt),
          Multiset.map_cons, Multiset.sum_cons]
        have huB := (hdef hlt).2
        omega
      · rw [Multiset.filter_cons_of_neg (p := fun B => weightP 1 B < c - n) Q hlt,
          Multiset.filter_cons_of_pos (p := fun B => ¬ weightP 1 B < c - n) Q hlt,
          Multiset.map_cons, Multiset.sum_cons]
        have hd0 : def1 c n B = 0 := by unfold def1; omega
        omega
  rw [← hsplit P ok, hU]

/-- Master structural bound for `BestExc1`: for EVERY excess row `A` (`x = min(A)`)
and EVERY deficit row `B` with `2 ≤ def1 c n B`, we have `exc1 A + def1 B ≤ x + 1`. -/
lemma exc1_add_def1_le_min {k n b c s : ℕ} {P : Pool} {A B : Bag} {x : ℕ}
    (hc : c = 3 * n + b) (hs : s = n + b) (hb : b ≤ n)
    (hK : 2 * (2 + k) ≤ n) (width : ∀ X ∈ P, ∀ z ∈ X, z ≤ k)
    (h : BestExc1 c n s P) (hA : A ∈ P) (hB : B ∈ P)
    (hAex : c - n < weightP 1 A) (hBdf : weightP 1 B < c - n)
    (hdB2 : 2 ≤ def1 c n B)
    (hx : x ∈ A) (hmin : ∀ z ∈ A, x ≤ z) :
    exc1 c n A + def1 c n B ≤ x + 1 := by
  by_contra! hbig
  have gA := h.ok A hA; have gB := h.ok B hB
  have hne : A ≠ B := by intro e; rw [e] at hAex; omega
  have hxk : x ≤ k := width A hA x hx
  have hx1 : 1 ≤ x := gA.1.pos x hx
  have hAkeep : s + x ≤ A.sum := by
    have hnot_tight : ¬ Tight s A := by
      intro ht
      have hcap := raw_cap_p (p := 2) (n := n) (k := k) (b := b) (c := c) (s := s)
        le_rfl hb hc hs hK gA.1.pos gA.1.cap ht (width A hA)
      have hrow := row_w1_diff hc hs gA.1 gA.2
      unfold unitsP at hrow
      have := gA.1.cap
      omega
    unfold Tight at hnot_tight
    push Not at hnot_tight
    obtain ⟨a, R, eA, hRs⟩ := hnot_tight
    have hxa : x ≤ a := hmin a (by rw [eA]; simp)
    rw [eA, Multiset.sum_cons]
    omega
  by_cases huB_big : x + 2 ≤ unitsP 2 c B
  · exact no_exc1_drop h hA hB hne hAex hBdf hx hAkeep huB_big (by unfold exc1 def1 at hbig; omega)
  have huB_le : unitsP 2 c B ≤ x + 1 := by omega
  have ⟨h2cardB, _, hdefB⟩ := row_identities_two hc hs gB.1 gB.2
  have ⟨_, huB_eq⟩ := hdefB hBdf
  have huB4 : 4 ≤ unitsP 2 c B := by omega
  have hx3 : 3 ≤ x := by omega
  have hgapB : ∀ y ∈ B, y < x → y + unitsP 2 c B < x := by
    intro y hyB hyx
    by_contra! hge
    exact no_exc1_swap1 h hA hB hne hAex hBdf hx hyB hyx
      (by omega) (by omega) (by unfold exc1 def1 at hbig; omega)
  let B_tiny := B.filter (fun y => y < x ∧ y < unitsP 2 c B)
  let B_hi := B.filter (fun y => ¬ (y < x ∧ y < unitsP 2 c B))
  have hBsplit : B_tiny + B_hi = B := Multiset.filter_add_not _ B
  by_cases htiny_big : x + 2 - unitsP 2 c B ≤ weightP 2 B_tiny
  · have hstep : ∀ y ∈ B_tiny, y + 2 ≤ unitsP 2 c B + 1 := by
      intro y hy
      have := (Multiset.mem_filter.mp hy).2
      omega
    obtain ⟨T, V1, eT, hlo, hhi⟩ := greedy_subbag_wt2 (W := unitsP 2 c B) hstep htiny_big
    have hTpos : 1 ≤ T.card := by
      by_contra! h0
      have hTe : T = 0 := Multiset.card_eq_zero.mp (by omega)
      rw [hTe, weightP_zero] at hlo
      omega
    have hTsub : ∀ y ∈ T, y ∈ B_tiny := fun y hy => by rw [eT]; simp [hy]
    have hTwt2_le : weightP 2 T ≤ x + 2 := by omega
    have hTwt1_lt : weightP 1 T < x + 1 := by
      by_cases hc1 : T.card = 1
      · obtain ⟨y, rfl⟩ := Multiset.card_eq_one.mp hc1
        have hy := (Multiset.mem_filter.mp (hTsub y (by simp))).2.1
        unfold weightP; simp; omega
      · unfold weightP at hTwt2_le ⊢; omega
    have hTwt1_ge2 : 2 ≤ weightP 1 T := by
      have hposT : Pos T := fun y hy => gB.1.pos y (Multiset.mem_filter.mp (hTsub y hy)).1
      have := hposT.le
      unfold weightP; omega
    exact no_exc1_swap_subbag h hA hB hne hAex hBdf hx
      (T := T) (V := V1 + B_hi) (by rw [← hBsplit, eT, add_assoc])
      hAkeep hTwt2_le (by omega) hTwt1_lt (by omega)
  · have htiny_lt : weightP 2 B_tiny ≤ x + 1 - unitsP 2 c B := by omega
    have htiny_card : 3 * B_tiny.card ≤ x + 1 - unitsP 2 c B := by
      have hpos_t : Pos B_tiny := fun y hy => gB.1.pos y (Multiset.mem_filter.mp hy).1
      have := hpos_t.le
      unfold weightP at htiny_lt; omega
    have hBcard_eq : B.card = B_tiny.card + B_hi.card := by
      rw [← hBsplit, Multiset.card_add]
    have hBsum_hi : B_hi.sum ≤ 2 * n + deltaP s B := by
      have h1 : B_tiny.sum + B_hi.sum = B.sum := by rw [← Multiset.sum_add, hBsplit]
      unfold deltaP; rw [hs] at *; omega
    have h2card_hi : 2 * B_hi.card + 2 * B_tiny.card + unitsP 2 c B + deltaP s B = 2 * n := by omega
    have hnz : (2 * x + 4 : ℤ) ≤ n := by exact_mod_cast (by omega : 2 * x + 4 ≤ n)
    have hxz : (3 : ℤ) ≤ x := by exact_mod_cast hx3
    have huz : (4 : ℤ) ≤ unitsP 2 c B := by exact_mod_cast huB4
    have hu_le_z : (unitsP 2 c B : ℤ) ≤ x + 1 := by exact_mod_cast huB_le
    have hδ_le_z : (deltaP s B : ℤ) + 4 ≤ unitsP 2 c B := by exact_mod_cast (by omega : deltaP s B + 4 ≤ unitsP 2 c B)
    have hδ_nn : (0 : ℤ) ≤ deltaP s B := Nat.cast_nonneg _
    have htc_z : (3 * (B_tiny.card : ℤ)) ≤ x + 1 - unitsP 2 c B := by
      have h1 : 3 * B_tiny.card + unitsP 2 c B ≤ x + 1 := by omega
      have h2 : ((3 * B_tiny.card + unitsP 2 c B : ℕ) : ℤ) ≤ ((x + 1 : ℕ) : ℤ) := by exact_mod_cast h1
      push_cast at h2; linarith
    have h2hi_z : (2 * (B_hi.card : ℤ)) + 2 * B_tiny.card + unitsP 2 c B + deltaP s B = 2 * n := by
      exact_mod_cast h2card_hi
    by_cases hall_x : ∀ y ∈ B_hi, x ≤ y
    · have hlb : x * B_hi.card ≤ B_hi.sum := card_cost hall_x
      have hlb_z : (x : ℤ) * B_hi.card ≤ 2 * n + deltaP s B := by
        exact_mod_cast (le_trans hlb hBsum_hi)
      nlinarith only [hlb_z, h2hi_z, htc_z, hnz, hxz, huz, hu_le_z, hδ_le_z, hδ_nn]
    · push Not at hall_x
      obtain ⟨y, hy_hi, hyx⟩ := hall_x
      have hy_mem : y ∈ B := (Multiset.mem_filter.mp hy_hi).1
      have hy_ge_u : unitsP 2 c B ≤ y := by
        have hnot := (Multiset.mem_filter.mp hy_hi).2
        omega
      have hy_gap := hgapB y hy_mem hyx
      have h2u_x : (2 * (unitsP 2 c B : ℤ) + 1) ≤ x := by exact_mod_cast (by omega : 2 * unitsP 2 c B + 1 ≤ x)
      have hall_u : ∀ z ∈ B_hi, unitsP 2 c B ≤ z := by
        intro z hz
        have hnot := (Multiset.mem_filter.mp hz).2
        by_cases hzx : z < x
        · omega
        · omega
      have hlb : unitsP 2 c B * B_hi.card ≤ B_hi.sum := card_cost hall_u
      have hlb_z : (unitsP 2 c B : ℤ) * B_hi.card ≤ 2 * n + deltaP s B := by
        exact_mod_cast (le_trans hlb hBsum_hi)
      nlinarith only [hlb_z, h2hi_z, htc_z, hnz, hxz, huz, h2u_x, hδ_le_z, hδ_nn]

/-- Helper: `card_bandP` upper bound `P.sum.card ≤ k * y 2`. -/
lemma card_bandP_le_mul_y2 {k : ℕ} (y : ℕ → ℕ)
    (hy : ∀ v, v < 2 + k → y (v + 1) ≤ y v) :
    (bandP 2 k y).card ≤ k * y 2 := by
  rw [card_bandP]
  have down : ∀ i < k, y (2 + 1 + i) ≤ y 2 := by
    intro i hi
    induction i with
    | zero => exact hy 2 (by omega)
    | succ i ih => exact (hy (2 + 1 + i) (by omega)).trans (ih (by omega))
  calc
    ∑ i ∈ range k, y (2 + 1 + i) ≤ ∑ _i ∈ range k, y 2 :=
      sum_le_sum fun i hi => down i (mem_range.mp hi)
    _ = k * y 2 := by simp

/-- Helper: `2 * y 0 + (k + 1) * y 2 ≥ n * m`. -/
lemma mass_y0_y2_lb {k m n : ℕ} (y : ℕ → ℕ)
    (hy : ∀ v, v < 2 + k → y (v + 1) ≤ y v)
    (mass : ∑ v ∈ range (2 + k + 1), y v = n * m) :
    n * m ≤ 2 * y 0 + (k + 1) * y 2 := by
  have hsplit : 2 + k + 1 = 3 + k := by omega
  rw [hsplit, sum_range_add] at mass
  simp only [sum_range_succ, sum_range_zero, zero_add] at mass
  have hband := card_bandP_le_mul_y2 y hy
  rw [card_bandP] at hband
  have h01 : y 1 ≤ y 0 := hy 0 (by omega)
  have htail : (∑ x ∈ range k, y (3 + x)) = ∑ i ∈ range k, y (2 + 1 + i) :=
    sum_congr rfl fun i _ => by congr 1
  rw [htail] at mass
  rw [Nat.add_mul, one_mul]
  omega

/-- Helper: `5 ≤ k` from `3 * n < c` and `y` nonincreasing on `0..(2 + k)`. -/
lemma five_le_k_of_three_n {k m n c : ℕ} (y : ℕ → ℕ)
    (hm : 1 ≤ m) (hc : 3 * n < c)
    (hy : ∀ v, v < 2 + k → y (v + 1) ≤ y v)
    (mass : ∑ v ∈ range (2 + k + 1), y v = n * m)
    (wt : ∑ v ∈ range (2 + k + 1), v * y v = c * m) :
    5 ≤ k := by
  have hpair : 2 * ∑ v ∈ range (2 + k + 1), v * y v ≤ (2 + k) * ∑ v ∈ range (2 + k + 1), y v := by
    have down : ∀ i j, i ≤ j → j ≤ 2 + k → y j ≤ y i := by
      intro i j ij jk
      induction j, ij using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ih => exact (hy j (by omega)).trans (ih (by omega))
    have hrefl : (∑ v ∈ range (2 + k + 1), v * y v) =
        ∑ v ∈ range (2 + k + 1), (2 + k - v) * y (2 + k - v) := by
      rw [← sum_range_reflect (fun v => v * y v) (2 + k + 1)]
      exact sum_congr rfl fun v _ => by simp
    have hsum_eq : (∑ v ∈ range (2 + k + 1), v * y v) +
        (∑ v ∈ range (2 + k + 1), (2 + k - v) * y v) =
        (2 + k) * ∑ v ∈ range (2 + k + 1), y v := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun v hv => ?_
      have hv' : v ≤ 2 + k := Nat.lt_succ_iff.mp (mem_range.mp hv)
      rw [← Nat.add_mul, Nat.add_sub_of_le hv']
    have hle : (∑ v ∈ range (2 + k + 1), (2 + k - v) * y (2 + k - v)) ≤
        ∑ v ∈ range (2 + k + 1), (2 + k - v) * y v := by
      have h2 : (∑ v ∈ range (2 + k + 1), v * y v) +
          (∑ v ∈ range (2 + k + 1), (2 + k - v) * y (2 + k - v)) ≤
          (∑ v ∈ range (2 + k + 1), v * y (2 + k - v)) +
          (∑ v ∈ range (2 + k + 1), (2 + k - v) * y v) := by
        rw [← sum_add_distrib, ← sum_add_distrib]
        refine sum_le_sum fun v hv => ?_
        have hv' : v ≤ 2 + k := Nat.lt_succ_iff.mp (mem_range.mp hv)
        rcases le_total v (2 + k - v) with h | h
        · have hdw := down v (2 + k - v) h (by omega)
          have hm1 := Nat.mul_le_mul_left (2 + k - v - v) hdw
          have e1 : v + (2 + k - v - v) = 2 + k - v := by omega
          nlinarith only [hm1, congrArg (· * y v) e1, congrArg (· * y (2 + k - v)) e1]
        · have hdw := down (2 + k - v) v h (by omega)
          have hm1 := Nat.mul_le_mul_left (v - (2 + k - v)) hdw
          have e1 : (2 + k - v) + (v - (2 + k - v)) = v := by omega
          nlinarith only [hm1, congrArg (· * y v) e1, congrArg (· * y (2 + k - v)) e1]
      have hrefl2 : (∑ v ∈ range (2 + k + 1), v * y (2 + k - v)) =
          ∑ v ∈ range (2 + k + 1), (2 + k - v) * y v := by
        rw [← sum_range_reflect (fun v => (2 + k - v) * y v) (2 + k + 1)]
        refine sum_congr rfl fun v hv => ?_
        have hv' : v ≤ 2 + k := Nat.lt_succ_iff.mp (mem_range.mp hv)
        have e1 : 2 + k + 1 - 1 - v = 2 + k - v := by omega
        rw [e1, show 2 + k - (2 + k - v) = v by omega]
      rw [← hrefl, hrefl2] at h2
      omega
    rw [← hrefl] at hle
    omega
  rw [mass, wt] at hpair
  have hcm : 2 * c * m ≤ (2 + k) * n * m := by linarith
  have h2c : 2 * c ≤ (2 + k) * n := Nat.le_of_mul_le_mul_right hcm (by omega)
  nlinarith only [h2c, hc]

/-- Main Zero-Budget Theorem for `Shift-by-2` (`2 * (2 + k) ≤ n`, `3 * n < c ≤ 4 * n`, ALL `m ≥ 1`):
every `BestExc1 c n s P` minimizer satisfies `totalExc1 c n P ≤ y 0` (equivalently `totalDef1 ≤ y 2`)! -/
theorem zero_budget_two {k m n b c s : ℕ} {P : Pool} (y : ℕ → ℕ)
    (hm1 : 1 ≤ m) (hc : c = 3 * n + b) (hs : s = n + b) (hb1 : 1 ≤ b) (hb : b ≤ n)
    (hK : 2 * (2 + k) ≤ n)
    (hy : ∀ v, v < 2 + k → y (v + 1) ≤ y v)
    (mass : ∑ v ∈ range (2 + k + 1), y v = n * m)
    (wt : ∑ v ∈ range (2 + k + 1), v * y v = c * m)
    (hm : P.card = m) (hsum : P.sum = bandP 2 k y)
    (h : BestExc1 c n s P) :
    totalExc1 c n P ≤ y 0 := by
  have hmass' : ∑ v ∈ range (k + 2 + 1), y v = n * m := by rwa [show k + 2 + 1 = 2 + k + 1 by omega]
  have hwt' : ∑ v ∈ range (k + 2 + 1), v * y v = c * m := by rwa [show k + 2 + 1 = 2 + k + 1 by omega]
  by_contra! hgt0
  have hgt2 : y 2 < totalDef1 c n P := (totalExc1_gt_iff_def1_gt y hc hs hmass' hwt' hm hsum).mp hgt0
  have hbal := totalExc1_balance y hc hs hmass' hwt' hm hsum
  have hk5 : 5 ≤ k := five_le_k_of_three_n y hm1 (by omega) hy mass wt
  have hfits : Fits k P := fits_bandP 2 k y hsum
  have width : ∀ X ∈ P, ∀ z ∈ X, z ≤ k := fun X hX z hz => inside hfits hX z hz
  have hPcard : P.sum.card ≤ k * y 2 := by rw [hsum]; exact card_bandP_le_mul_y2 y hy
  have hU_id := units_deficit_identity y hc hs mass wt hm hsum h.ok
  let D := P.filter (fun B => weightP 1 B < c - n)
  let ND := P.filter (fun B => ¬ weightP 1 B < c - n)
  let E := P.filter (fun A => c - n < weightP 1 A)
  have hD_sub : ∀ Q : Pool, (Q.filter (fun B => weightP 1 B < c - n)).card +
      (Q.filter (fun A => c - n < weightP 1 A)).card ≤ Q.card := by
    intro Q
    induction Q using Multiset.induction_on with
    | empty => simp
    | cons X Q ih =>
      rw [Multiset.card_cons]
      by_cases h1 : weightP 1 X < c - n
      · have h2 : ¬ c - n < weightP 1 X := by omega
        rw [Multiset.filter_cons_of_pos (p := fun B => weightP 1 B < c - n) Q h1,
          Multiset.filter_cons_of_neg (p := fun A => c - n < weightP 1 A) Q h2, Multiset.card_cons]
        omega
      · rw [Multiset.filter_cons_of_neg (p := fun B => weightP 1 B < c - n) Q h1]
        by_cases h2 : c - n < weightP 1 X
        · rw [Multiset.filter_cons_of_pos (p := fun A => c - n < weightP 1 A) Q h2, Multiset.card_cons]; omega
        · rw [Multiset.filter_cons_of_neg (p := fun A => c - n < weightP 1 A) Q h2]; omega
  have hED_le : D.card + E.card ≤ m := by rw [← hm]; exact hD_sub P
  have hE_sum : (E.map (exc1 c n)).sum = totalExc1 c n P := by
    have aux : ∀ Q : Pool, ((Q.filter (fun A => c - n < weightP 1 A)).map (exc1 c n)).sum =
        totalExc1 c n Q := by
      intro Q
      induction Q using Multiset.induction_on with
      | empty => simp [totalExc1]
      | cons X Q ih =>
        rw [totalExc1_cons]
        by_cases hlt : c - n < weightP 1 X
        · rw [Multiset.filter_cons_of_pos (p := fun A => c - n < weightP 1 A) Q hlt, Multiset.map_cons, Multiset.sum_cons, ih]
        · rw [Multiset.filter_cons_of_neg (p := fun A => c - n < weightP 1 A) Q hlt, ih]
          have : exc1 c n X = 0 := by unfold exc1; omega
          omega
    exact aux P
  have hD_sum : (D.map (def1 c n)).sum = totalDef1 c n P := by
    have aux : ∀ Q : Pool, ((Q.filter (fun B => weightP 1 B < c - n)).map (def1 c n)).sum =
        totalDef1 c n Q := by
      intro Q
      induction Q using Multiset.induction_on with
      | empty => simp [totalDef1]
      | cons X Q ih =>
        rw [totalDef1_cons]
        by_cases hlt : weightP 1 X < c - n
        · rw [Multiset.filter_cons_of_pos (p := fun B => weightP 1 B < c - n) Q hlt, Multiset.map_cons, Multiset.sum_cons, ih]
        · rw [Multiset.filter_cons_of_neg (p := fun B => weightP 1 B < c - n) Q hlt, ih]
          have : def1 c n X = 0 := by unfold def1; omega
          omega
    exact aux P
  -- Case 1: every deficit row has `def1 ≤ 1`.
  by_cases hdef1 : ∀ B ∈ P, def1 c n B ≤ 1
  · have hD_gt : y 2 < D.card := by
      have hle : (D.map (def1 c n)).sum ≤ D.card := by
        have aux : ∀ Q : Pool, (∀ B ∈ Q, def1 c n B ≤ 1) → (Q.map (def1 c n)).sum ≤ Q.card := by
          intro Q hQ
          induction Q using Multiset.induction_on with
          | empty => simp
          | cons X Q ih =>
            have h1 := hQ X (by simp)
            have h2 := ih (fun Y hY => hQ Y (by simp [hY]))
            simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
            omega
        exact aux D (fun B hB => hdef1 B (Multiset.mem_filter.mp hB).1)
      omega
    have hmass_lb := mass_y0_y2_lb y hy mass
    have hbig_ex : ∃ A ∈ E, k + 1 ≤ exc1 c n A := by
      by_contra! hall
      have hle : (E.map (exc1 c n)).sum ≤ k * E.card := by
        have aux : ∀ Q : Pool, (∀ A ∈ Q, exc1 c n A ≤ k) → (Q.map (exc1 c n)).sum ≤ k * Q.card := by
          intro Q hQ
          induction Q using Multiset.induction_on with
          | empty => simp
          | cons X Q ih =>
            have h1 := hQ X (by simp)
            have h2 := ih (fun Y hY => hQ Y (by simp [hY]))
            simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.mul_succ]
            omega
        exact aux E (fun A hA => Nat.lt_succ_iff.mp (hall A hA))
      rw [hE_sum] at hle
      nlinarith only [hle, hgt0, hED_le, hD_gt, hmass_lb, hK]
    obtain ⟨A, hAE, hA_big⟩ := hbig_ex
    have hA : A ∈ P := (Multiset.mem_filter.mp hAE).1
    have hAex : c - n < weightP 1 A := (Multiset.mem_filter.mp hAE).2
    have gA := h.ok A hA
    have hAne : 1 ≤ A.card := by
      by_contra! h0
      have h0' : A.card = 0 := by omega
      have e0 := Multiset.card_eq_zero.mp h0'
      have := gA.2; rw [e0] at this; simp at this; omega
    obtain ⟨x, R, eA, _⟩ := min_item hAne
    have hxA : x ∈ A := by rw [eA]; simp
    have hxk : x ≤ k := width A hA x hxA
    have ⟨_, hA_id, _⟩ := row_identities_two hc hs gA.1 gA.2
    have hAδ := (hA_id hAex).2
    have hB_card : ∀ B ∈ D, k + 4 ≤ B.card := by
      intro B hBD
      have hB : B ∈ P := (Multiset.mem_filter.mp hBD).1
      have hBdf : weightP 1 B < c - n := (Multiset.mem_filter.mp hBD).2
      have gB := h.ok B hB
      have hne : A ≠ B := by intro e; rw [e] at hAex; omega
      have huB_le : unitsP 2 c B ≤ k + 1 := by
        by_contra! huB_big
        exact no_exc1_drop h hA hB hne hAex hBdf hxA
          (by unfold deltaP at hAδ; omega) (by omega) (by unfold exc1 at hA_big; omega)
      have ⟨h2c, _, hB_id⟩ := row_identities_two hc hs gB.1 gB.2
      have huB_eq := (hB_id hBdf).2
      have hdB1 : 1 ≤ def1 c n B := by unfold def1; omega
      omega
    have hD_card_sum : (k + 4) * D.card ≤ P.sum.card := by
      have h1 : (k + 4) * D.card ≤ (D.map Multiset.card).sum := by
        have aux : ∀ Q : Pool, (∀ B ∈ Q, k + 4 ≤ B.card) → (k + 4) * Q.card ≤ (Q.map Multiset.card).sum := by
          intro Q hQ
          induction Q using Multiset.induction_on with
          | empty => simp
          | cons X Q ih =>
            have hx1 := hQ X (by simp)
            have hih := ih (fun Y hY => hQ Y (by simp [hY]))
            simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.mul_succ]
            omega
        exact aux D hB_card
      have h2 : (D.map Multiset.card).sum ≤ (P.map Multiset.card).sum := by
        have hsp := Multiset.filter_add_not (fun B : Bag => weightP 1 B < c - n) P
        have := congrArg (fun Q : Pool => (Q.map Multiset.card).sum) hsp
        simp only [Multiset.map_add, Multiset.sum_add] at this
        dsimp only [D]
        omega
      have h3 : (P.map Multiset.card).sum = P.sum.card := by
        have aux : ∀ Q : Pool, (Q.map Multiset.card).sum = Q.sum.card := by
          intro Q
          induction Q using Multiset.induction_on with
          | empty => simp
          | cons X Q ih => simp [ih]
        exact aux P
      omega
    nlinarith only [hD_card_sum, hPcard, hD_gt]
  -- Now ∃ B0 ∈ P with 2 ≤ def1 c n B0!
  push Not at hdef1
  obtain ⟨B0, hB0, hB0_2⟩ := hdef1
  have hB0_df : weightP 1 B0 < c - n := by unfold def1 at hB0_2; omega
  -- Helper: algebraic bound on `u_A` for every excess row `A ∈ E` given a bound `exc1 A + d0 ≤ min(A) + 1`.
  have hE_u_bound : ∀ (d0 : ℕ), 2 ≤ d0 → (∃ Bd ∈ P, d0 ≤ def1 c n Bd) →
      ∀ A ∈ E, (if d0 ≥ 3 then exc1 c n A ≤ unitsP 2 c A else exc1 c n A ≤ unitsP 2 c A + 1) := by
    intro d0 hd0 ⟨Bd, hBd, hBd_d0⟩ A hAE
    have hA : A ∈ P := (Multiset.mem_filter.mp hAE).1
    have hAex : c - n < weightP 1 A := (Multiset.mem_filter.mp hAE).2
    have hBd_df : weightP 1 Bd < c - n := by unfold def1 at hBd_d0; omega
    have gA := h.ok A hA
    have hAne : 1 ≤ A.card := by
      by_contra! h0
      have h0' : A.card = 0 := by omega
      have e0 := Multiset.card_eq_zero.mp h0'
      have := gA.2; rw [e0] at this; simp at this; omega
    obtain ⟨x, R, eA, hminA⟩ := min_item hAne
    have hxA : x ∈ A := by rw [eA]; simp
    have hxk : x ≤ k := width A hA x hxA
    have hle := exc1_add_def1_le_min hc hs hb hK width h hA hBd hAex hBd_df (by omega) hxA hminA
    have ⟨_, hA_id, _⟩ := row_identities_two hc hs gA.1 gA.2
    have ⟨hAcard, hAδ⟩ := hA_id hAex
    have hAsum_le : A.sum ≤ 2 * n + 2 * exc1 c n A + unitsP 2 c A := by
      unfold deltaP at hAδ; rw [hs] at *; omega
    have hAx_lb : x * A.card ≤ A.sum := card_cost hminA
    have hAx_z : (x : ℤ) * (n - exc1 c n A - unitsP 2 c A) ≤ 2 * n + 2 * exc1 c n A + unitsP 2 c A := by
      have h1 : x * A.card ≤ 2 * n + 2 * exc1 c n A + unitsP 2 c A := le_trans hAx_lb hAsum_le
      have h2 : (A.card : ℤ) = (n : ℤ) - exc1 c n A - unitsP 2 c A := by omega
      have h3 : ((x * A.card : ℕ) : ℤ) ≤ ((2 * n + 2 * exc1 c n A + unitsP 2 c A : ℕ) : ℤ) := by exact_mod_cast h1
      push_cast at h3; rw [h2] at h3; linarith
    have hnz : (2 * x + 4 : ℤ) ≤ n := by exact_mod_cast (by omega : 2 * x + 4 ≤ n)
    have hn14 : (14 : ℤ) ≤ n := by exact_mod_cast (by omega : 14 ≤ n)
    have hez : (1 : ℤ) ≤ exc1 c n A := by exact_mod_cast (by unfold exc1; omega : 1 ≤ exc1 c n A)
    have huz : (0 : ℤ) ≤ unitsP 2 c A := Nat.cast_nonneg _
    split_ifs with hd3
    · have hex : (exc1 c n A : ℤ) + 2 ≤ x := by exact_mod_cast (by omega : exc1 c n A + 2 ≤ x)
      have hx3 : (3 : ℤ) ≤ x := by omega
      have : (exc1 c n A : ℤ) ≤ unitsP 2 c A := by
        nlinarith only [hAx_z, hnz, hex, hx3, hez, huz]
      exact_mod_cast this
    · have hex : (exc1 c n A : ℤ) + 1 ≤ x := by exact_mod_cast (by omega : exc1 c n A + 1 ≤ x)
      by_cases hx2 : x = 2
      · omega
      · by_cases hx3 : x = 3
        · have hx3z : (x : ℤ) = 3 := by exact_mod_cast hx3
          have : (exc1 c n A : ℤ) ≤ unitsP 2 c A + 1 := by
            nlinarith only [hAx_z, hn14, hex, hx3z, hez, huz]
          exact_mod_cast this
        · have hx4z : (4 : ℤ) ≤ x := by exact_mod_cast (by omega : 4 ≤ x)
          have : (exc1 c n A : ℤ) ≤ unitsP 2 c A + 1 := by
            nlinarith only [hAx_z, hnz, hex, hx4z, hez, huz]
          exact_mod_cast this
  have hE_u_le_ND : (E.map (unitsP 2 c)).sum ≤ (ND.map (unitsP 2 c)).sum := by
    have aux : ∀ Q : Pool,
        ((Q.filter (fun A => c - n < weightP 1 A)).map (unitsP 2 c)).sum ≤
        ((Q.filter (fun B => ¬ weightP 1 B < c - n)).map (unitsP 2 c)).sum := by
      intro Q
      induction Q using Multiset.induction_on with
      | empty => simp
      | cons X Q ih =>
        by_cases h1 : c - n < weightP 1 X
        · have h2 : ¬ weightP 1 X < c - n := by omega
          rw [Multiset.filter_cons_of_pos (p := fun A => c - n < weightP 1 A) Q h1,
            Multiset.filter_cons_of_pos (p := fun B => ¬ weightP 1 B < c - n) Q h2,
            Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
          omega
        · rw [Multiset.filter_cons_of_neg (p := fun A => c - n < weightP 1 A) Q h1]
          by_cases h2 : ¬ weightP 1 X < c - n
          · rw [Multiset.filter_cons_of_pos (p := fun B => ¬ weightP 1 B < c - n) Q h2, Multiset.map_cons, Multiset.sum_cons]; omega
          · rw [Multiset.filter_cons_of_neg (p := fun B => ¬ weightP 1 B < c - n) Q h2]; exact ih
    exact aux P
  -- Case 2: ∃ B ∈ P with `3 ≤ def1 c n B`.
  by_cases hdef3 : ∃ B ∈ P, 3 ≤ def1 c n B
  · have hEu : totalExc1 c n P ≤ (ND.map (unitsP 2 c)).sum := by
      have h1 : (E.map (exc1 c n)).sum ≤ (E.map (unitsP 2 c)).sum := by
        have aux : ∀ Q : Pool, (∀ A ∈ Q, exc1 c n A ≤ unitsP 2 c A) →
            (Q.map (exc1 c n)).sum ≤ (Q.map (unitsP 2 c)).sum := by
          intro Q hQ
          induction Q using Multiset.induction_on with
          | empty => simp
          | cons X Q ih =>
            have hx1 := hQ X (by simp)
            have hih := ih (fun Y hY => hQ Y (by simp [hY]))
            simp only [Multiset.map_cons, Multiset.sum_cons]; omega
        exact aux E (fun A hAE => by simpa using hE_u_bound 3 (by omega) hdef3 A hAE)
      omega
    have h01 : y 1 ≤ y 0 := hy 0 (by omega)
    dsimp only [D, ND] at hU_id hEu
    omega
  -- Case 3: every deficit row has `def1 ≤ 2`, and `B0` has `def1 = 2`.
  · push Not at hdef3
    have hdef2_all : ∀ B ∈ D, def1 c n B ≤ 2 := fun B hB =>
      Nat.lt_succ_iff.mp (hdef3 B (Multiset.mem_filter.mp hB).1)
    have h2D_gt : y 2 < 2 * D.card := by
      have hle : (D.map (def1 c n)).sum ≤ 2 * D.card := by
        have aux : ∀ Q : Pool, (∀ B ∈ Q, def1 c n B ≤ 2) → (Q.map (def1 c n)).sum ≤ 2 * Q.card := by
          intro Q hQ
          induction Q using Multiset.induction_on with
          | empty => simp
          | cons X Q ih =>
            have h1 := hQ X (by simp)
            have h2 := ih (fun Y hY => hQ Y (by simp [hY]))
            simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.mul_succ]; omega
        exact aux D hdef2_all
      omega
    let Etight := P.filter (fun A => c - n < weightP 1 A ∧ unitsP 2 c A < exc1 c n A)
    have hEu_tight : totalExc1 c n P ≤ (ND.map (unitsP 2 c)).sum + Etight.card := by
      have h1 : (E.map (exc1 c n)).sum ≤ (E.map (unitsP 2 c)).sum + Etight.card := by
        have hstep := hE_u_bound 2 le_rfl ⟨B0, hB0, hB0_2⟩
        have aux : ∀ Q : Pool,
            (∀ A ∈ Q, c - n < weightP 1 A → exc1 c n A ≤ unitsP 2 c A + 1) →
            ((Q.filter (fun A => c - n < weightP 1 A)).map (exc1 c n)).sum ≤
            ((Q.filter (fun A => c - n < weightP 1 A)).map (unitsP 2 c)).sum +
              (Q.filter (fun A => c - n < weightP 1 A ∧ unitsP 2 c A < exc1 c n A)).card := by
          intro Q hQ
          induction Q using Multiset.induction_on with
          | empty => simp
          | cons X Q ih =>
            have hih := ih (fun Y hY => hQ Y (by simp [hY]))
            by_cases hlt : c - n < weightP 1 X
            · have hle := hQ X (by simp) hlt
              rw [Multiset.filter_cons_of_pos (p := fun A => c - n < weightP 1 A) Q hlt]
              by_cases hu : unitsP 2 c X < exc1 c n X
              · rw [Multiset.filter_cons_of_pos (p := fun A => c - n < weightP 1 A ∧ unitsP 2 c A < exc1 c n A) Q ⟨hlt, hu⟩,
                  Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
                omega
              · rw [Multiset.filter_cons_of_neg (p := fun A => c - n < weightP 1 A ∧ unitsP 2 c A < exc1 c n A) Q (fun hc => hu hc.2),
                  Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
                omega
            · rw [Multiset.filter_cons_of_neg (p := fun A => c - n < weightP 1 A) Q hlt,
                Multiset.filter_cons_of_neg (p := fun A => c - n < weightP 1 A ∧ unitsP 2 c A < exc1 c n A) Q (fun hc => hlt hc.1)]
              exact hih
        exact aux P (fun A hA hAex => by simpa using hstep A (Multiset.mem_filter.mpr ⟨hA, hAex⟩))
      omega
    have h01 : y 1 ≤ y 0 := hy 0 (by omega)
    have hδ_lt_Et : (D.map (deltaP s)).sum + 3 ≤ Etight.card := by
      dsimp only [D, ND, Etight] at hU_id hEu_tight ⊢
      omega
    -- Disjoint card sum on `D` and `Etight`: `(n - 2) * D.card + Etight.card ≤ P.sum.card + ∑_{B ∈ D} δ_B`.
    have hcard_disj : (n - 2) * D.card + Etight.card ≤ P.sum.card + (D.map (deltaP s)).sum := by
      have h1 : (D.map Multiset.card).sum + (Etight.map Multiset.card).sum ≤ P.sum.card := by
        have aux : ∀ Q : Pool,
            ((Q.filter (fun B => weightP 1 B < c - n)).map Multiset.card).sum +
            ((Q.filter (fun A => c - n < weightP 1 A ∧ unitsP 2 c A < exc1 c n A)).map Multiset.card).sum ≤
            Q.sum.card := by
          intro Q
          induction Q using Multiset.induction_on with
          | empty => simp
          | cons X Q ih =>
            rw [Multiset.sum_cons, Multiset.card_add]
            by_cases h1 : weightP 1 X < c - n
            · have h2 : ¬ (c - n < weightP 1 X ∧ unitsP 2 c X < exc1 c n X) := fun hc => by omega
              rw [Multiset.filter_cons_of_pos (p := fun B => weightP 1 B < c - n) Q h1,
                Multiset.filter_cons_of_neg (p := fun A => c - n < weightP 1 A ∧ unitsP 2 c A < exc1 c n A) Q h2,
                Multiset.map_cons, Multiset.sum_cons]
              omega
            · rw [Multiset.filter_cons_of_neg (p := fun B => weightP 1 B < c - n) Q h1]
              by_cases h2 : c - n < weightP 1 X ∧ unitsP 2 c X < exc1 c n X
              · rw [Multiset.filter_cons_of_pos (p := fun A => c - n < weightP 1 A ∧ unitsP 2 c A < exc1 c n A) Q h2, Multiset.map_cons, Multiset.sum_cons]; omega
              · rw [Multiset.filter_cons_of_neg (p := fun A => c - n < weightP 1 A ∧ unitsP 2 c A < exc1 c n A) Q h2]; omega
        exact aux P
      have h2 : (n - 2) * D.card ≤ (D.map Multiset.card).sum + (D.map (deltaP s)).sum := by
        have aux : ∀ Q : Pool, (∀ B ∈ Q, GoodTwo c s B ∧ weightP 1 B < c - n ∧ def1 c n B ≤ 2) →
            (n - 2) * Q.card ≤ (Q.map Multiset.card).sum + (Q.map (deltaP s)).sum := by
          intro Q hQ
          induction Q using Multiset.induction_on with
          | empty => simp
          | cons X Q ih =>
            have ⟨gX, hXdf, hXd2⟩ := hQ X (by simp)
            have hih := ih (fun Y hY => hQ Y (by simp [hY]))
            have ⟨_, _, hXid⟩ := row_identities_two hc hs gX.1 gX.2
            have hXc := (hXid hXdf).1
            simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.mul_succ]
            omega
        exact aux D (fun B hB =>
          ⟨h.ok B (Multiset.mem_filter.mp hB).1, (Multiset.mem_filter.mp hB).2, hdef2_all B hB⟩)
      have h3 : Etight.card ≤ (Etight.map Multiset.card).sum := by
        have aux : ∀ Q : Pool, (∀ A ∈ Q, 1 ≤ A.card) → Q.card ≤ (Q.map Multiset.card).sum := by
          intro Q hQ
          induction Q using Multiset.induction_on with
          | empty => simp
          | cons X Q ih =>
            have hx1 := hQ X (by simp)
            have hih := ih (fun Y hY => hQ Y (by simp [hY]))
            simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]; omega
        refine aux Etight fun A hA => ?_
        have gA := h.ok A (Multiset.mem_filter.mp hA).1
        by_contra! h0
        have h0' : A.card = 0 := by omega
        have e0 := Multiset.card_eq_zero.mp h0'
        have := gA.2; rw [e0] at this; simp at this; omega
      omega
    have hcontra : (n - 2) * D.card < k * y 2 := by omega
    have hlower : (k + 1) * (2 * D.card) ≤ (n - 2) * D.card := by
      have : 2 * (k + 1) ≤ n - 2 := by omega
      nlinarith only [this]
    nlinarith only [hcontra, hlower, h2D_gt]

end ZeroBudgetProof

end ShiftTwo
