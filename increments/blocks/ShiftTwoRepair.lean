import ShiftTwoCore
import Positive
import Prescribed

/-!
Length repair infrastructure for `Shift-by-p` (`p ≥ 2`) and the `p = 2` (`3n < c ≤ 4n`)
structural reduction.

Parametric in `p ≥ 2`:
- `initialP`: lifts `Savings.initial` to a legal `Shift-by-p` pool covering `bandP p k y`.
- `swap_subbag`: generic two-row exchange on a `BestP p c s` pool.
- `direct_drop` (`T0`), `swap_one_gen` (`T1_gen`), `swap_ones` (`T2`).

Specialized to `p = 2` (`c = 3 * n + b`, `b ≤ n`, `s = n + b`, `2 * (2 + k) ≤ n`):
- `over_avg_delta_ge_two`: parity implies every over-average row has `s + u_A + 2 ≤ A.sum`.
- `bad_count_one_lb`: `n - b + 2 * (s - B.sum) ≤ B.count 1 + unitsP 2 c B`.
- `bad_count_12_lb`: `k + 10 ≤ 2 * (2 * B.count 1 + B.count 2)` for any bad row with `u_B ≤ k + 1`.
- `exists_rich_donor`: `∃ D ∈ P, 3 * D.count 1 < unitsP 2 c D` when `B.sum < s` and `u_B ≤ 2`.
- `three_row_subbag`: generic three-row exchange on a `BestP p c s` pool.
- `delta2_reduce_A`: universal `Δwt = 0, Δsum = -2` decomposition `(S_A, a1, a2)` for any
  legal `p = 2` row with `δ_A = 2, u_A = 0` (`S_A ⊆ A`, `weightP 2 S_A = 3 * a1 + 4 * a2`,
  `S_A.sum = a1 + 2 * a2 + 2`).
-/
namespace ShiftTwo
open Finset

section Initial
open PositiveBlocks (band Down)

/-- Filter values `≥ p + 1` from a positive block and shift to `i = v - p`. -/
def encodeP (p : ℕ) : Bag →+ Bag :=
  { toFun := fun B => (B.filter (fun v => p + 1 ≤ v)).map (fun v => v - p)
    map_zero' := by simp
    map_add' := by intros; simp [Multiset.filter_add, Multiset.map_add] }

lemma encodeP_legal {p c : ℕ} {B : Bag} (h : B.sum = c) :
    LegalP p c (encodeP p B) := by
  constructor
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hx
    have := (Multiset.mem_filter.mp hv).2
    omega
  · have hwt : ∀ X : Bag, (∀ v ∈ X, p + 1 ≤ v) →
        weightP p (X.map (fun v => v - p)) = X.sum := by
      intro X hX
      induction X using Multiset.induction_on with
      | empty => simp [weightP]
      | cons v X ih =>
        have hv := hX v (by simp)
        have ih' := ih (fun t ht => hX t (by simp [ht]))
        rw [Multiset.map_cons, weightP_cons, Multiset.sum_cons, ih']
        omega
    have hfilt : weightP p (encodeP p B) = (B.filter (fun v => p + 1 ≤ v)).sum :=
      hwt _ (fun v hv => (Multiset.mem_filter.mp hv).2)
    rw [hfilt, ← h]
    have eq := congrArg Multiset.sum (Multiset.filter_add_not (fun v => p + 1 ≤ v) B)
    rw [Multiset.sum_add] at eq
    omega

lemma encodeP_band {p k : ℕ} (y : ℕ → ℕ) :
    encodeP p (band (p + k) y) = bandP p k y := by
  unfold band bandP
  rw [map_sum, sum_range_add]
  have hlo : (∑ i ∈ range p, encodeP p (Multiset.replicate (y (i + 1)) (i + 1))) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have hi' := mem_range.mp hi
    change ((Multiset.replicate _ _).filter (fun v => p + 1 ≤ v)).map _ = 0
    rw [Multiset.filter_eq_nil.mpr]
    · simp
    · intro v hv
      rw [(Multiset.mem_replicate.mp hv).2]
      omega
  rw [hlo, zero_add]
  refine sum_congr rfl fun i _ => ?_
  change ((Multiset.replicate (y (p + i + 1)) (p + i + 1)).filter
    (fun v => p + 1 ≤ v)).map (fun v => v - p) =
    Multiset.replicate (y (p + 1 + i)) (i + 1)
  rw [Multiset.filter_eq_self.mpr]
  · rw [Multiset.map_replicate, show p + i + 1 - p = i + 1 by omega,
      show p + i + 1 = p + 1 + i by omega]
  · intro v hv
    rw [(Multiset.mem_replicate.mp hv).2]
    omega

/-- Lift `PositiveBlocks.positive_all` to an initial legal `Shift-by-p` pool for ANY `p ≥ 1`. -/
lemma initialP {p k m c : ℕ} (hp : 1 ≤ p) (y : ℕ → ℕ) (hc : p + k ≤ c)
    (hy : ∀ v, 1 ≤ v → v < p + k → y (v + 1) ≤ y v)
    (wt : ∑ i ∈ range (p + k + 1), i * y i = c * m) :
    ∃ P : Pool, P.card = m ∧ P.sum = bandP p k y ∧ ∀ B ∈ P, LegalP p c B := by
  have down : Down (p + k) y := by
    intro i j hi ij
    induction j, ij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j ij ih =>
      intro hj
      exact (hy j (by omega) (by omega)).trans (ih (by omega))
  have w : (band (p + k) y).sum = c * m := by
    have hsum : (band (p + k) y).sum = ∑ i ∈ range (p + k + 1), i * y i := by
      unfold band
      rw [sum_range_succ']
      simp only [zero_mul, add_zero]
      let S : Bag →+ ℕ :=
        { toFun := Multiset.sum
          map_zero' := by simp
          map_add' := by intros; simp }
      change S (∑ i ∈ range (p + k), Multiset.replicate (y (i + 1)) (i + 1)) = _
      rw [map_sum]
      refine sum_congr rfl fun i _ => ?_
      change (Multiset.replicate (y (i + 1)) (i + 1)).sum = (i + 1) * y (i + 1)
      rw [Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id, mul_comm]
    exact hsum.trans wt
  have pack := (PositiveBlocks.positive_all c (by omega)).small hc y down ⟨m, w⟩
  obtain ⟨f, hf, e⟩ := pack.index (by omega) w
  refine ⟨∑ i, ({encodeP p (f i)} : Pool), by simp [Multiset.card_sum], ?_, ?_⟩
  · simp only [Multiset.sum_sum, Multiset.sum_singleton, ← map_sum, e, encodeP_band]
  · intro B hb
    obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hb
    rw [Multiset.mem_singleton.mp hi]
    exact encodeP_legal (hf i)

end Initial

section Exchanges
variable {p c s k : ℕ} {P : Pool} {A B D : Bag}

/-- Generic two-row exchange contradicting `BestP p c s P`. -/
lemma swap_subbag (h : BestP p c s P) (hA : A ∈ P) (hB : B ∈ P) (hne : A ≠ B)
    {S T U V : Bag} (eA : A = S + U) (eB : B = T + V)
    (lA : LegalP p c (T + U)) (lB : LegalP p c (S + V))
    (imp : lossP s (T + U) + lossP s (S + V) < lossP s A + lossP s B) : False := by
  obtain ⟨P1, e1⟩ := Multiset.exists_cons_of_mem hA
  rw [e1, Multiset.mem_cons] at hB
  obtain ⟨P2, e2⟩ := Multiset.exists_cons_of_mem (hB.resolve_left hne.symm)
  have pool : P = A ::ₘ B ::ₘ P2 := by rw [e1, e2]
  let Q : Pool := (T + U) ::ₘ (S + V) ::ₘ P2
  have hcard : Q.card = P.card := by simp [Q, pool]
  have hsum : Q.sum = P.sum := by
    simp only [Q, pool, Multiset.sum_cons, eA, eB]
    ac_rfl
  have hok : ∀ X ∈ Q, LegalP p c X := by
    intro X hX
    rcases Multiset.mem_cons.mp hX with rfl | hX
    · exact lA
    rcases Multiset.mem_cons.mp hX with rfl | hX
    · exact lB
    · exact h.ok X (by rw [pool]; simp [hX])
  have hle := h.best Q hcard hsum hok
  simp only [Q, pool, excessP_cons] at hle
  omega

/-- Generic three-row exchange contradicting `BestP p c s P`. -/
lemma three_row_subbag (h : BestP p c s P)
    (hA : A ∈ P) (hB : B ∈ P) (hD : D ∈ P)
    (hAB : A ≠ B) (hAD : A ≠ D) (hBD : B ≠ D)
    {A' B' D' : Bag}
    (lA : LegalP p c A') (lB : LegalP p c B') (lD : LegalP p c D')
    (same : A' + B' + D' = A + B + D)
    (imp : lossP s A' + lossP s B' + lossP s D' < lossP s A + lossP s B + lossP s D) : False := by
  obtain ⟨P1, e1⟩ := Multiset.exists_cons_of_mem hA
  rw [e1, Multiset.mem_cons] at hB
  obtain ⟨P2, e2⟩ := Multiset.exists_cons_of_mem (hB.resolve_left hAB.symm)
  rw [e1, e2, Multiset.mem_cons, Multiset.mem_cons] at hD
  obtain ⟨P3, e3⟩ := Multiset.exists_cons_of_mem ((hD.resolve_left hAD.symm).resolve_left hBD.symm)
  have pool : P = A ::ₘ B ::ₘ D ::ₘ P3 := by rw [e1, e2, e3]
  let Q : Pool := A' ::ₘ B' ::ₘ D' ::ₘ P3
  have hcard : Q.card = P.card := by simp [Q, pool]
  have hsum : Q.sum = P.sum := by
    simp only [Q, pool, Multiset.sum_cons]
    calc
      A' + (B' + (D' + P3.sum)) = (A' + B' + D') + P3.sum := by ac_rfl
      _ = (A + B + D) + P3.sum := by rw [same]
      _ = A + (B + (D + P3.sum)) := by ac_rfl
  have hok : ∀ X ∈ Q, LegalP p c X := by
    intro X hX
    rcases Multiset.mem_cons.mp hX with rfl | hX
    · exact lA
    rcases Multiset.mem_cons.mp hX with rfl | hX
    · exact lB
    rcases Multiset.mem_cons.mp hX with rfl | hX
    · exact lD
    · exact h.ok X (by rw [pool]; simp [hX])
  have hle := h.best Q hcard hsum hok
  simp only [Q, pool, excessP_cons] at hle
  omega

/-- `T0`: direct drop of `x ∈ A` (`s ≤ R.sum`) into bad `B` forces `unitsP p c B < x + p`. -/
lemma direct_drop_lt (h : BestP p c s P) (hA : A ∈ P) (hB : B ∈ P)
    (bad : B.sum < s) {x : ℕ} {R : Bag} (eA : A = x ::ₘ R) (hR : s ≤ R.sum) :
    unitsP p c B < x + p := by
  by_contra! fit
  have hne : A ≠ B := by intro e; rw [e] at eA; rw [eA, Multiset.sum_cons] at bad; omega
  have legA := h.ok A hA
  have legB := h.ok B hB
  have posA := legA.pos
  rw [eA, pos_cons] at posA
  have hcapA := legA.cap
  rw [eA, weightP_cons] at hcapA
  have hcapB := legB.cap
  unfold unitsP at fit
  refine swap_subbag h hA hB hne (S := {x}) (T := 0) (U := R) (V := B)
    (by rw [eA, Multiset.singleton_add]) (by simp)
    ⟨by simpa using posA.2, by simp; omega⟩
    ⟨by rw [Multiset.singleton_add, pos_cons]; exact ⟨posA.1, legB.pos⟩,
      by rw [Multiset.singleton_add, weightP_cons]; omega⟩ ?_
  have hlossA : lossP s A = 0 := by unfold lossP; rw [eA, Multiset.sum_cons]; omega
  have hlossR : lossP s (0 + R) = 0 := by unfold lossP; simp; omega
  have hlossB' : lossP s ({x} + B) < lossP s B := by
    unfold lossP; rw [Multiset.sum_add, Multiset.sum_singleton]; omega
  omega

/-- `T1_gen`: 1-for-1 swap `x ∈ A ↔ y ∈ B` rules out `1 ≤ x - y ≤ unitsP p c B`
whenever `A.sum ≥ s`, `B.sum < s`, and `x - y < (A.sum - s) + (s - B.sum)`. -/
lemma no_swap_one_gen (h : BestP p c s P) (hA : A ∈ P) (hB : B ∈ P)
    (hApos : s < A.sum) (bad : B.sum < s)
    {x y : ℕ} (hx : x ∈ A) (hy : y ∈ B)
    (hyx : y < x) (hu : x - y ≤ unitsP p c B)
    (hgap : x - y < (A.sum - s) + (s - B.sum)) : False := by
  have hne : A ≠ B := by intro e; rw [e] at hApos; omega
  obtain ⟨U, eA⟩ := Multiset.exists_cons_of_mem hx
  obtain ⟨V, eB⟩ := Multiset.exists_cons_of_mem hy
  have legA := h.ok A hA
  have legB := h.ok B hB
  have posA := legA.pos; rw [eA, pos_cons] at posA
  have posB := legB.pos; rw [eB, pos_cons] at posB
  have capA := legA.cap; rw [eA, weightP_cons] at capA
  have capB := legB.cap; rw [eB, weightP_cons] at capB
  unfold unitsP at hu; rw [eB, weightP_cons] at hu
  refine swap_subbag h hA hB hne (S := {x}) (T := {y}) (U := U) (V := V)
    (by rw [eA, Multiset.singleton_add]) (by rw [eB, Multiset.singleton_add])
    ⟨by rw [Multiset.singleton_add, pos_cons]; exact ⟨posB.1, posA.2⟩,
      by rw [Multiset.singleton_add, weightP_cons]; omega⟩
    ⟨by rw [Multiset.singleton_add, pos_cons]; exact ⟨posA.1, posB.2⟩,
      by rw [Multiset.singleton_add, weightP_cons]; omega⟩ ?_
  simp only [lossP] at hgap ⊢
  rw [eA, Multiset.sum_cons] at hApos hgap ⊢
  rw [eB, Multiset.sum_cons] at bad hgap ⊢
  simp only [Multiset.singleton_add, Multiset.sum_cons]
  omega

/-- Extract `a` copies of `1` and `d` copies of `2` from `B`. -/
def pairBag (a d : ℕ) : Bag := Multiset.replicate a 1 + Multiset.replicate d 2

lemma pairBag_pos (a d : ℕ) : Pos (pairBag a d) := by
  intro x hx
  rcases Multiset.mem_add.mp hx with h1 | h2
  · rw [(Multiset.mem_replicate.mp h1).2]
  · rw [(Multiset.mem_replicate.mp h2).2]; omega

lemma pairBag_card (a d : ℕ) : (pairBag a d).card = a + d := by
  simp [pairBag]

lemma pairBag_sum (a d : ℕ) : (pairBag a d).sum = a + 2 * d := by
  simp [pairBag, mul_comm]

lemma pairBag_weight (p a d : ℕ) : weightP p (pairBag a d) = (p + 1) * a + (p + 2) * d := by
  rw [weightP, pairBag_sum, pairBag_card]
  ring

lemma extract_pairBag {a d : ℕ} (h1 : a ≤ B.count 1) (h2 : d ≤ B.count 2) :
    ∃ V, B = pairBag a d + V := by
  have hsub : ∀ v n (X : Bag), n ≤ X.count v → ∃ W, X = Multiset.replicate n v + W := by
    intro v n X hn
    induction n generalizing X with
    | zero => exact ⟨X, by simp⟩
    | succ n ih =>
      have hv : v ∈ X := Multiset.count_pos.mp (by omega)
      obtain ⟨X', e⟩ := Multiset.exists_cons_of_mem hv
      rw [e, Multiset.count_cons_self] at hn
      obtain ⟨W, hW⟩ := ih X' (by omega)
      exact ⟨W, by rw [e, hW, Multiset.replicate_succ, Multiset.cons_add]⟩
  obtain ⟨W, hW⟩ := hsub 1 a B h1
  have h2W : d ≤ W.count 2 := by
    have := congrArg (Multiset.count 2) hW
    simp [Multiset.count_replicate] at this
    omega
  obtain ⟨V, hV⟩ := hsub 2 d W h2W
  exact ⟨V, by rw [hW, hV, pairBag, add_assoc]⟩

/-- `T2`: exchanging `x ∈ A` with `t` copies of `1` from `B` (`1 ≤ t < x`). -/
lemma no_swap_ones (h : BestP p c s P) (hA : A ∈ P) (hB : B ∈ P)
    (hApos : s < A.sum) (bad : B.sum < s)
    {x t : ℕ} (hx : x ∈ A) (ht : t ≤ B.count 1) (htx : t < x)
    (hfitB : x + p ≤ (p + 1) * t + unitsP p c B)
    (hfitA : (p + 1) * t ≤ x + p + unitsP p c A)
    (hgap : x - t < (A.sum - s) + (s - B.sum)) : False := by
  have hne : A ≠ B := by intro e; rw [e] at hApos; omega
  obtain ⟨U, eA⟩ := Multiset.exists_cons_of_mem hx
  obtain ⟨V, eB⟩ := extract_pairBag (a := t) (d := 0) ht (Nat.zero_le _)
  have eB' : B = Multiset.replicate t 1 + V := by simpa [pairBag] using eB
  have legA := h.ok A hA
  have legB := h.ok B hB
  have posA := legA.pos; rw [eA, pos_cons] at posA
  have posB := legB.pos; rw [eB', pos_add] at posB
  have capA := legA.cap; rw [eA, weightP_cons] at capA
  have capB := legB.cap; rw [eB', weightP_add] at capB
  have htw : weightP p (Multiset.replicate t 1) = (p + 1) * t := by
    simpa [pairBag] using pairBag_weight p t 0
  have hts : (Multiset.replicate t 1).sum = t := by
    simp
  unfold unitsP at hfitA hfitB
  rw [eA, weightP_cons] at hfitA
  rw [eB', weightP_add, htw] at hfitB
  refine swap_subbag h hA hB hne (S := {x}) (T := Multiset.replicate t 1) (U := U) (V := V)
    (by rw [eA, Multiset.singleton_add]) eB'
    ⟨pos_add.mpr ⟨by simpa [pairBag] using pairBag_pos t 0, posA.2⟩,
      by rw [weightP_add, htw]; omega⟩
    ⟨by rw [Multiset.singleton_add, pos_cons]; exact ⟨posA.1, posB.2⟩,
      by rw [Multiset.singleton_add, weightP_cons]; omega⟩ ?_
  simp only [lossP] at hgap ⊢
  rw [eA, Multiset.sum_cons] at hApos hgap ⊢
  rw [eB', Multiset.sum_add, hts] at bad hgap ⊢
  simp only [Multiset.sum_add, hts, Multiset.singleton_add, Multiset.sum_cons]
  omega

/-- Generic `pairBag` swap: `x ∈ A ↔ pairBag a d ⊆ B`. -/
lemma no_swap_pairBag (h : BestP p c s P) (hA : A ∈ P) (hB : B ∈ P)
    (hApos : s < A.sum) (bad : B.sum < s)
    {x a d : ℕ} (hx : x ∈ A) (ha : a ≤ B.count 1) (hd : d ≤ B.count 2)
    (hlt : a + 2 * d < x)
    (hfitB : x + p ≤ (p + 1) * a + (p + 2) * d + unitsP p c B)
    (hfitA : (p + 1) * a + (p + 2) * d ≤ x + p + unitsP p c A)
    (hgap : x - (a + 2 * d) < (A.sum - s) + (s - B.sum)) : False := by
  have hne : A ≠ B := by intro e; rw [e] at hApos; omega
  obtain ⟨U, eA⟩ := Multiset.exists_cons_of_mem hx
  obtain ⟨V, eB⟩ := extract_pairBag ha hd
  have legA := h.ok A hA
  have legB := h.ok B hB
  have posA := legA.pos; rw [eA, pos_cons] at posA
  have posB := legB.pos; rw [eB, pos_add] at posB
  have capA := legA.cap; rw [eA, weightP_cons] at capA
  have capB := legB.cap; rw [eB, weightP_add, pairBag_weight] at capB
  unfold unitsP at hfitA hfitB
  rw [eA, weightP_cons] at hfitA
  rw [eB, weightP_add, pairBag_weight] at hfitB
  refine swap_subbag h hA hB hne (S := {x}) (T := pairBag a d) (U := U) (V := V)
    (by rw [eA, Multiset.singleton_add]) eB
    ⟨pos_add.mpr ⟨pairBag_pos a d, posA.2⟩,
      by rw [weightP_add, pairBag_weight]; omega⟩
    ⟨by rw [Multiset.singleton_add, pos_cons]; exact ⟨posA.1, posB.2⟩,
      by rw [Multiset.singleton_add, weightP_cons]; omega⟩ ?_
  simp only [lossP] at hgap ⊢
  rw [eA, Multiset.sum_cons] at hApos hgap ⊢
  rw [eB, Multiset.sum_add, pairBag_sum] at bad hgap ⊢
  simp only [Multiset.sum_add, pairBag_sum, Multiset.singleton_add, Multiset.sum_cons]
  omega

end Exchanges

section TwoStruct
variable {n k b c s : ℕ} {P : Pool} {A B : Bag}

/-- At `p = 2`, parity of `δ_A + u_A = 2 * (n - A.card)` forces every over-average row
to satisfy `s + unitsP 2 c A + 2 ≤ A.sum`. -/
lemma over_avg_delta_ge_two (hc : c = 3 * n + b) (hs : s = n + b)
    (leg : LegalP 2 c A) (over : s + c < A.sum + weightP 2 A) :
    s + unitsP 2 c A + 2 ≤ A.sum := by
  have hcap := leg.cap
  unfold unitsP at *
  unfold weightP at *
  rw [hc, hs] at *
  omega

/-- Lower bound on copies of `1` in any bad row `B` at `p = 2`. -/
lemma bad_count_one_lb (hc : c = 3 * n + b) (hs : s = n + b) (hb : b ≤ n)
    (leg : LegalP 2 c B) (bad : B.sum < s) :
    n - b + 2 * (s - B.sum) ≤ B.count 1 + unitsP 2 c B := by
  have hcap := leg.cap
  have hpos := leg.pos
  have hsplit : ∀ X : Bag, Pos X → 2 * X.card ≤ X.sum + X.count 1 := by
    intro X hX
    induction X using Multiset.induction_on with
    | empty => simp
    | cons x X ih =>
      obtain ⟨hx, hX'⟩ := pos_cons.mp hX
      have := ih hX'
      rw [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons]
      by_cases h1 : x = 1
      · subst h1; simp; omega
      · simp [Ne.symm h1]; omega
  have h1 := hsplit B hpos
  unfold unitsP at *
  unfold weightP at *
  rw [hc, hs] at *
  omega

/-- At `p = 2`, `u_B = 0` on a bad row forces `b ≥ 3`, `s - B.sum ≥ 2`, and `4 ≤ B.count 1`. -/
lemma bad_zero_units (hc : c = 3 * n + b) (hs : s = n + b) (hb : b ≤ n)
    (leg : LegalP 2 c B) (bad : B.sum < s) (hz : unitsP 2 c B = 0) :
    3 ≤ b ∧ 2 ≤ s - B.sum ∧ 4 ≤ B.count 1 := by
  have hcap := leg.cap
  have hle := leg.pos.le
  have h1 := bad_count_one_lb hc hs hb leg bad
  unfold unitsP at *
  unfold weightP at *
  rw [hc, hs] at *
  omega

/-- At `p = 2`, any bad row with `u_B ≤ 2` contains at least one `1` (and at least two if `u_B ∈ {0, 2}`). -/
lemma bad_small_units_ones (hc : c = 3 * n + b) (hs : s = n + b) (hb : b ≤ n)
    (leg : LegalP 2 c B) (bad : B.sum < s) (hu : unitsP 2 c B ≤ 2) :
    1 ≤ B.count 1 ∧ (unitsP 2 c B = 0 ∨ unitsP 2 c B = 2 → 2 ≤ B.count 1) := by
  have h1 := bad_count_one_lb hc hs hb leg bad
  have hcap := leg.cap
  unfold unitsP at *
  unfold weightP at *
  rw [hc, hs] at *
  refine ⟨by omega, fun hor => ?_⟩
  rcases hor with h0 | h2 <;> omega

/-- Universal lower bound on `2 * count_1(B) + count_2(B)` for any bad row with `u_B ≤ k + 1`. -/
lemma bad_count_12_lb (hc : c = 3 * n + b) (hs : s = n + b) (hb : b ≤ n)
    (hK : 2 * (2 + k) ≤ n) (leg : LegalP 2 c B) (bad : B.sum < s) (hu : unitsP 2 c B ≤ k + 1) :
    k + 10 ≤ 2 * (2 * B.count 1 + B.count 2) := by
  have hsplit : ∀ X : Bag, Pos X → 3 * X.card ≤ X.sum + 2 * X.count 1 + X.count 2 := by
    intro X hX
    induction X using Multiset.induction_on with
    | empty => simp
    | cons x X ih =>
      obtain ⟨hx, hX'⟩ := pos_cons.mp hX
      have := ih hX'
      rw [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons, Multiset.count_cons]
      by_cases h1 : x = 1
      · subst h1; simp; omega
      · by_cases h2 : x = 2
        · subst h2; simp; omega
        · simp [Ne.symm h1, Ne.symm h2]; omega
  have h12 := hsplit B leg.pos
  have hcap := leg.cap
  unfold unitsP at *
  unfold weightP at *
  rw [hc, hs] at *
  omega

/-- For any bad row with `u_B ≤ 2`, `2 * B.count 1 + B.count 2 ≥ n + 1`, hence
`B.count 1 + 2 * B.count 2 ≥ k + 3` whenever `2 * (2 + k) ≤ n`. -/
lemma bad_small_units_12 (hc : c = 3 * n + b) (hs : s = n + b) (hb : b ≤ n)
    (hK : 2 * (2 + k) ≤ n) (leg : LegalP 2 c B) (bad : B.sum < s) (hu : unitsP 2 c B ≤ 2) :
    n + 1 ≤ 2 * B.count 1 + B.count 2 ∧ k + 3 ≤ B.count 1 + 2 * B.count 2 := by
  have hsplit : ∀ X : Bag, Pos X → 3 * X.card ≤ X.sum + 2 * X.count 1 + X.count 2 := by
    intro X hX
    induction X using Multiset.induction_on with
    | empty => simp
    | cons x X ih =>
      obtain ⟨hx, hX'⟩ := pos_cons.mp hX
      have := ih hX'
      rw [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons, Multiset.count_cons]
      by_cases h1 : x = 1
      · subst h1; simp; omega
      · by_cases h2 : x = 2
        · subst h2; simp; omega
        · simp [Ne.symm h1, Ne.symm h2]; omega
  have h12 := hsplit B leg.pos
  have hcap := leg.cap
  unfold unitsP at *
  unfold weightP at *
  rw [hc, hs] at *
  exact ⟨by omega, by omega⟩

/-- Extract a `pairBag a d` of exact sum `t = a + 2 * d` from `B` whenever
`1 ≤ B.count 1` and `t ≤ B.count 1 + 2 * B.count 2`. -/
lemma exists_pairBag_sum {t : ℕ} (h1 : 1 ≤ B.count 1) (hsum : t ≤ B.count 1 + 2 * B.count 2) :
    ∃ a d, a ≤ B.count 1 ∧ d ≤ B.count 2 ∧ a + 2 * d = t := by
  by_cases he : t ≤ 2 * B.count 2
  · by_cases hp : t % 2 = 0
    · exact ⟨0, t / 2, by omega, by omega, by omega⟩
    · exact ⟨1, t / 2, h1, by omega, by omega⟩
  · exact ⟨t - 2 * B.count 2, B.count 2, by omega, le_rfl, by omega⟩

/-- From `y 1 ≥ y 2 ≥ y 3 = P.sum.count 1`, the pool satisfies
`3 * P.sum.count 1 ≤ (P.map (unitsP 2 c)).sum`, so any bad row with `u_B ≤ 2`
forces a donor `D ∈ P` with `3 * D.count 1 < unitsP 2 c D`. -/
lemma exists_rich_donor {m : ℕ} (y : ℕ → ℕ)
    (hs : s + 2 * n = c)
    (h12 : y 2 ≤ y 1) (h23 : P.sum.count 1 ≤ y 2)
    (mass : ∑ v ∈ range (2 + k + 1), y v = n * m)
    (wt : ∑ v ∈ range (2 + k + 1), v * y v = c * m)
    (hm : P.card = m) (hsum : P.sum = bandP 2 k y)
    (ok : ∀ X ∈ P, LegalP 2 c X)
    (hB : B ∈ P) (hu : unitsP 2 c B ≤ 2) (hc1 : 1 ≤ B.count 1) :
    ∃ D ∈ P, 3 * D.count 1 < unitsP 2 c D := by
  obtain ⟨hS, hC, hW⟩ := momentsP (p := 2) y hs mass wt
  simp only [sum_range_succ, sum_range_zero, zero_add] at hS hC hW
  have htot := total_unitsP ok
  rw [hm, hsum] at htot
  have hamt : 3 * P.sum.count 1 ≤ (P.map (unitsP 2 c)).sum := by omega
  have hcnt : ∀ Q : Pool, Q.sum.count 1 = (Q.map (fun X => X.count 1)).sum := by
    intro Q
    induction Q using Multiset.induction_on with
    | empty => simp
    | cons X Q ih => simp [ih]
  by_contra! no
  have all_le : ∀ Q : Pool, (∀ X ∈ Q, X ∈ P) →
      (Q.map (unitsP 2 c)).sum ≤ 3 * (Q.map (fun X => X.count 1)).sum := by
    intro Q hQ
    induction Q using Multiset.induction_on with
    | empty => simp
    | cons X Q ih =>
      have hX := no X (hQ X (by simp))
      have hQ' := ih (fun Y hY => hQ Y (by simp [hY]))
      simp only [Multiset.map_cons, Multiset.sum_cons]
      omega
  obtain ⟨R, eP⟩ := Multiset.exists_cons_of_mem hB
  have hR := all_le R (fun Y hY => by rw [eP]; simp [hY])
  rw [eP, hcnt, Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons] at hamt
  omega

/-- Universal `Δwt = 0, Δsum = -2` decomposition for any legal `p = 2` row with `δ_A = 2, u_A = 0`. -/
lemma delta2_reduce_A (hc : c = 3 * n + b) (hs : s = n + b) (hb : b ≤ n)
    (leg : LegalP 2 c A) (hδ : A.sum = s + 2) (hu : unitsP 2 c A = 0) :
    ∃ (S U : Bag) (a1 a2 : ℕ), A = S + U ∧
      weightP 2 S = 3 * a1 + 4 * a2 ∧
      S.sum = a1 + 2 * a2 + 2 ∧
      ((a1 = 4 ∧ a2 = 0) ∨ (a1 = 3 ∧ a2 = 0) ∨ (a1 = 2 ∧ a2 = 1) ∨
       (a1 = 2 ∧ a2 = 0) ∨ (a1 = 1 ∧ a2 = 1) ∨ (a1 = 0 ∧ 2 ≤ a2)) := by
  have hcap := leg.cap
  have hpos := leg.pos
  unfold unitsP at hu
  unfold weightP at hcap hu
  rw [hc, hs] at *
  have hn1 : 1 ≤ n := by
    by_contra! h0
    have hn0 : n = 0 := by omega
    subst hn0
    have hcard0 : A.card = 0 := by omega
    rw [Multiset.card_eq_zero.mp hcard0] at hδ
    simp at hδ
  have hcard : A.card = n - 1 := by omega
  have hne : 1 ≤ A.card := by
    by_contra! h0
    have hcard0 : A.card = 0 := by omega
    rw [Multiset.card_eq_zero.mp hcard0] at hδ
    simp at hδ
  have hsurp : A.card + b + 3 = A.sum := by omega
  by_cases h6 : ∃ q ∈ A, 6 ≤ q
  · obtain ⟨q, hq, hq6⟩ := h6
    obtain ⟨W, eW⟩ := Multiset.exists_cons_of_mem hq
    have hsplitW : 2 * W.card ≤ W.sum + W.count 1 := by
      have : ∀ X : Bag, Pos X → 2 * X.card ≤ X.sum + X.count 1 := by
        intro X hX
        induction X using Multiset.induction_on with
        | empty => simp
        | cons x X ih =>
          obtain ⟨hx, hX'⟩ := pos_cons.mp hX
          have := ih hX'
          rw [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons]
          by_cases h1 : x = 1
          · subst h1; simp; omega
          · simp [Ne.symm h1]; omega
      exact this W (pos_cons.mp (eW ▸ hpos)).2
    have hWcard : W.card + 1 = A.card := by rw [eW, Multiset.card_cons]
    have hWsum : q + W.sum = A.sum := by rw [eW, Multiset.sum_cons]
    have h1W : q - 6 ≤ W.count 1 := by omega
    obtain ⟨U, hU⟩ := extract_pairBag (a := q - 6) (d := 0) h1W (Nat.zero_le _)
    have hU' : W = Multiset.replicate (q - 6) 1 + U := by simpa [pairBag] using hU
    refine ⟨q ::ₘ Multiset.replicate (q - 6) 1, U, 0, q - 4, ?_, ?_, ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))))⟩
    · rw [eW, hU', Multiset.cons_add]
    · rw [weightP_cons]
      have htw : weightP 2 (Multiset.replicate (q - 6) 1) = 3 * (q - 6) := by
        simpa [pairBag] using pairBag_weight 2 (q - 6) 0
      rw [htw]; omega
    · rw [Multiset.sum_cons]
      have hts : (Multiset.replicate (q - 6) 1).sum = q - 6 := by
        simp
      rw [hts]; omega
  push Not at h6
  by_cases h5 : 5 ∈ A
  · obtain ⟨U, eU⟩ := Multiset.exists_cons_of_mem h5
    exact ⟨{5}, U, 1, 1, by rw [eU, Multiset.singleton_add],
      by simp [weightP], by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
  by_cases h4 : 4 ∈ A
  · obtain ⟨U, eU⟩ := Multiset.exists_cons_of_mem h4
    exact ⟨{4}, U, 2, 0, by rw [eU, Multiset.singleton_add],
      by simp [weightP], by simp, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  -- Every entry of A is in {1, 2, 3}.
  have h123 : ∀ x ∈ A, x ≤ 3 := by
    intro x hx
    have hlt := h6 x hx
    have hne5 : x ≠ 5 := fun e => h5 (e ▸ hx)
    have hne4 : x ≠ 4 := fun e => h4 (e ▸ hx)
    omega
  have hsum123 : ∀ X : Bag, Pos X → (∀ x ∈ X, x ≤ 3) →
      X.sum = X.card + X.count 2 + 2 * X.count 3 := by
    intro X hX hle3
    induction X using Multiset.induction_on with
    | empty => simp
    | cons x X ih =>
      obtain ⟨hx, hX'⟩ := pos_cons.mp hX
      have hx3 := hle3 x (by simp)
      have := ih hX' (fun y hy => hle3 y (by simp [hy]))
      rw [Multiset.sum_cons, Multiset.card_cons, Multiset.count_cons, Multiset.count_cons]
      have : x = 1 ∨ x = 2 ∨ x = 3 := by omega
      rcases this with rfl | rfl | rfl <;> simp <;> omega
  have hcnt_eq := hsum123 A hpos h123
  by_cases h2ge3 : 3 ≤ A.count 2
  · obtain ⟨U, eU⟩ := extract_pairBag (a := 0) (d := 3) (Nat.zero_le _) h2ge3
    refine ⟨pairBag 0 3, U, 4, 0, eU, ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩
    · rw [pairBag_weight]
    · rw [pairBag_sum]
  by_cases h3ge1 : 1 ≤ A.count 3
  · have h3m : 3 ∈ A := Multiset.count_pos.mp h3ge1
    obtain ⟨W, eW⟩ := Multiset.exists_cons_of_mem h3m
    by_cases h2ge1 : 1 ≤ A.count 2
    · have h2W : 2 ∈ W := by
        have := congrArg (Multiset.count 2) eW
        simp at this
        exact Multiset.count_pos.mp (by omega)
      obtain ⟨U, eU⟩ := Multiset.exists_cons_of_mem h2W
      exact ⟨{3, 2}, U, 3, 0, by rw [eW, eU]; simp [Multiset.insert_eq_cons],
        by simp [weightP], by simp, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · have h3ge2 : 2 ≤ A.count 3 := by omega
      have h3W : 3 ∈ W := by
        have := congrArg (Multiset.count 3) eW
        simp at this
        exact Multiset.count_pos.mp (by omega)
      obtain ⟨U, eU⟩ := Multiset.exists_cons_of_mem h3W
      exact ⟨{3, 3}, U, 2, 1, by rw [eW, eU]; simp [Multiset.insert_eq_cons],
        by simp [weightP], by simp, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  · omega

/-- Helper: any non-empty bag contains a minimum element. -/
lemma exists_min_mem {X : Bag} (hne : X ≠ 0) : ∃ x ∈ X, ∀ y ∈ X, x ≤ y := by
  induction X using Multiset.induction_on with
  | empty => exact (hne rfl).elim
  | cons a R ih =>
    by_cases hR : R = 0
    · subst hR; exact ⟨a, by simp, fun y hy => by simp at hy; omega⟩
    · obtain ⟨m, hm, hmin⟩ := ih hR
      by_cases ham : a ≤ m
      · exact ⟨a, by simp, fun y hy => by
          rcases Multiset.mem_cons.mp hy with rfl | hy'
          · exact le_rfl
          · exact ham.trans (hmin y hy')⟩
      · exact ⟨m, by simp [hm], fun y hy => by
          rcases Multiset.mem_cons.mp hy with rfl | hy'
          · omega
          · exact hmin y hy'⟩

/-- Lower bound on `X.sum` from a uniform lower bound on entries. -/
lemma mul_card_le_sum {X : Bag} {l : ℕ} (h : ∀ y ∈ X, l ≤ y) : l * X.card ≤ X.sum := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons a R ih =>
    have ha := h a (by simp)
    have hR := ih (fun y hy => h y (by simp [hy]))
    rw [Multiset.card_cons, Multiset.sum_cons]
    linarith

/-- Any legal `p = 2` row with `δ_A ≥ u_A + 2` and `min A = x ≥ 3` satisfies `x ≤ δ_A`
when `2 * (2 + k) ≤ n`, `b ≤ n`, and `x ≤ k`. -/
lemma over_avg_min_le_delta (hc : c = 3 * n + b) (hs : s = n + b) (hb : b ≤ n)
    (hK : 2 * (2 + k) ≤ n) (leg : LegalP 2 c A)
    (hδu : s + unitsP 2 c A + 2 ≤ A.sum)
    {x : ℕ} (hx3 : 3 ≤ x) (hxk : x ≤ k) (hmin : ∀ y ∈ A, x ≤ y) :
    s + x ≤ A.sum := by
  by_contra! hlt
  have hsum_lb := mul_card_le_sum hmin
  have hcap := leg.cap
  unfold unitsP at hδu
  unfold weightP at hcap hδu
  rw [hc, hs] at *
  set dA := A.sum - (n + b)
  set uA := 3 * n + b - (A.sum + 2 * A.card)
  have hdA_eq : A.sum = n + b + dA := by omega
  have huA_eq : A.sum + 2 * A.card + uA = 3 * n + b := by omega
  have h2card : 2 * A.card = 2 * n - dA - uA := by omega
  have hle_sum : A.sum ≤ 2 * n + dA := by omega
  have hdu : uA + 2 ≤ dA := by omega
  have hdA_lt : dA ≤ x - 1 := by omega
  have h2n : 2 * (2 * n + dA) ≥ x * (2 * n - dA - uA) := by
    calc x * (2 * n - dA - uA) = x * (2 * A.card) := by rw [h2card]
      _ = 2 * (x * A.card) := by ring
      _ ≤ 2 * A.sum := by omega
      _ ≤ 2 * (2 * n + dA) := by omega
  have hsz : 2 * n - 2 * x + 4 ≤ 2 * n - dA - uA := by omega
  have hmul : x * (2 * n - 2 * x + 4) ≤ 2 * (2 * n + x - 1) := by
    have h1 := Nat.mul_le_mul_left x hsz
    omega
  have hkn : 4 * x + 8 ≤ 2 * n := by omega
  -- Rewrite in ℤ for effortless nlinarith.
  have hiz : (x : ℤ) * (2 * n - 2 * x + 4) ≤ 2 * (2 * n + x - 1) := by
    have hsub1 : 2 * x ≤ 2 * n := by omega
    have hsub2 : 1 ≤ 2 * n + x := by omega
    zify [hsub1, hsub2] at hmul
    linarith
  have hkz : (4 * x + 8 : ℤ) ≤ 2 * n := by exact_mod_cast hkn
  have hxz : (3 : ℤ) ≤ x := by exact_mod_cast hx3
  nlinarith

/-- Any legal `p = 2` bag without `1` satisfies `3 * B.card ≤ B.sum + B.count 2`. -/
lemma card_le_sum_add_count2 {X : Bag} (hpos : Pos X) (hno1 : X.count 1 = 0) :
    3 * X.card ≤ X.sum + X.count 2 := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons a R ih =>
    obtain ⟨ha, hR⟩ := pos_cons.mp hpos
    have hno1' : R.count 1 + (if a = 1 then 1 else 0) = 0 := by
      have := hno1; rw [Multiset.count_cons] at this; simpa [eq_comm] using this
    have hno1R : R.count 1 = 0 := by split at hno1' <;> omega
    have hne1 : a ≠ 1 := by intro e; subst e; simp at hno1'
    have hih := ih hR hno1R
    rw [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons]
    by_cases h2 : a = 2
    · subst h2; simp; omega
    · simp [Ne.symm h2]; omega

/-- Any legal `p = 2` bag without `1` satisfies `2 * B.card ≤ B.sum`. -/
lemma two_card_le_sum_no1 {X : Bag} (hpos : Pos X) (hno1 : X.count 1 = 0) :
    2 * X.card ≤ X.sum := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons a R ih =>
    obtain ⟨ha, hR⟩ := pos_cons.mp hpos
    have hno1' : R.count 1 + (if a = 1 then 1 else 0) = 0 := by
      have := hno1; rw [Multiset.count_cons] at this; simpa [eq_comm] using this
    have hno1R : R.count 1 = 0 := by split at hno1' <;> omega
    have hne1 : a ≠ 1 := by intro e; subst e; simp at hno1'
    have hih := ih hR hno1R
    rw [Multiset.card_cons, Multiset.sum_cons]
    omega

/-- Any `X` with `X.count 1 = 1` and `X.sum ≤ 2 * X.card` has `X.card ≤ X.count 2 + 2`. -/
lemma count2_of_count1_one {X : Bag} (hpos : Pos X) (hc1 : X.count 1 = 1)
    (hbal : X.sum ≤ 2 * X.card) : X.card ≤ X.count 2 + 2 := by
  have haux : ∀ R : Bag, Pos R → R.count 1 = 0 → R.sum ≤ 2 * R.card + 1 → R.card ≤ R.count 2 + 1 := by
    intro R hR h0 hle
    have h3 := card_le_sum_add_count2 hR h0
    omega
  have h1m : 1 ∈ X := Multiset.count_pos.mp (by omega)
  obtain ⟨R, eR⟩ := Multiset.exists_cons_of_mem h1m
  have hR0 : R.count 1 = 0 := by
    have := congrArg (Multiset.count 1) eR
    rw [Multiset.count_cons_self] at this
    omega
  have hRpos := (pos_cons.mp (eR ▸ hpos)).2
  have hRbal : R.sum ≤ 2 * R.card + 1 := by
    rw [eR, Multiset.sum_cons, Multiset.card_cons] at hbal; omega
  have hR2 := haux R hRpos hR0 hRbal
  have hc2 : R.count 2 = X.count 2 := by
    have := congrArg (Multiset.count 2) eR
    rw [Multiset.count_cons] at this; simp at this; exact this.symm
  have hcard : X.card = R.card + 1 := by rw [eR, Multiset.card_cons]
  omega

/-- Convenience wrapper for `direct_drop_lt` taking `x ∈ A` and `s + x ≤ A.sum`. -/
lemma no_direct_drop (h : BestP 2 c s P) (hA : A ∈ P) (hB : B ∈ P)
    (bad : B.sum < s) {x : ℕ} (hx : x ∈ A) (hAx : s + x ≤ A.sum)
    (hfit : x + 2 ≤ unitsP 2 c B) : False := by
  obtain ⟨R, eR⟩ := Multiset.exists_cons_of_mem hx
  have hR : s ≤ R.sum := by rw [eR, Multiset.sum_cons] at hAx; omega
  have hlt := direct_drop_lt h hA hB bad eR hR
  omega

/-- No over-average row `A` and bad row `B` with `1 ∈ B` and `u_B ≥ 3` can coexist
in a `BestP 2 c s P` minimizer! -/
lemma no_over_avg_uB_ge3_has1 (hc : c = 3 * n + b) (hs : s = n + b) (hb : b ≤ n)
    (hK : 2 * (2 + k) ≤ n) (width : ∀ X ∈ P, ∀ x ∈ X, x ≤ k)
    (h : BestP 2 c s P) (hA : A ∈ P) (hB : B ∈ P)
    (over : s + c < A.sum + weightP 2 A) (bad : B.sum < s)
    (huB : 3 ≤ unitsP 2 c B) (hc1 : 1 ≤ B.count 1) : False := by
  have legA := h.ok A hA
  have legB := h.ok B hB
  have hδu := over_avg_delta_ge_two hc hs legA over
  have hApos : s < A.sum := by omega
  have hAne : A ≠ 0 := by
    intro e; rw [e] at hApos; simp at hApos
  obtain ⟨x, hxA, hmin⟩ := exists_min_mem hAne
  have hx1 : 1 ≤ x := legA.pos x hxA
  have hxk : x ≤ k := width A hA x hxA
  -- Step 1: rule out x = 1 via T0.
  by_cases hxeq1 : x = 1
  · subst hxeq1
    exact no_direct_drop h hA hB bad hxA (by omega) huB
  -- Step 2: rule out x = 2 via T1 (2 ↔ 1).
  have h1m : 1 ∈ B := Multiset.count_pos.mp hc1
  by_cases hxeq2 : x = 2
  · subst hxeq2
    exact no_swap_one_gen h hA hB hApos bad hxA h1m (by omega) (by omega) (by omega)
  -- Step 3: x ≥ 3 implies x ≤ δ_A, hence x < δ_A + η.
  have hx3 : 3 ≤ x := by omega
  have hxδ : s + x ≤ A.sum := over_avg_min_le_delta hc hs hb hK legA hδu hx3 hxk hmin
  -- Step 4: T1 (x ↔ 1) forces u_B + 2 ≤ x.
  by_cases huB_big : x - 1 ≤ unitsP 2 c B
  · exact no_swap_one_gen h hA hB hApos bad hxA h1m (by omega) huB_big (by omega)
  have huB_le : unitsP 2 c B + 2 ≤ x := by omega
  -- Step 5: either 1^t kills x via T2, or (c1B, d) kills x via no_swap_pairBag.
  let t := (x + 2 - unitsP 2 c B + 2) / 3
  by_cases ht1 : t ≤ B.count 1
  · exact no_swap_ones h hA hB hApos bad hxA ht1 (by dsimp [t]; omega)
      (by dsimp [t]; omega) (by dsimp [t]; omega) (by dsimp [t]; omega)
  -- Now c1B < t; use unweakened 3*|B| ≤ B.sum + 2*c1B + c2B.
  have hsplit : ∀ X : Bag, Pos X → 3 * X.card ≤ X.sum + 2 * X.count 1 + X.count 2 := by
    intro X hX
    induction X using Multiset.induction_on with
    | empty => simp
    | cons a R ih =>
      obtain ⟨ha, hR⟩ := pos_cons.mp hX
      have := ih hR
      rw [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons, Multiset.count_cons]
      by_cases h1 : a = 1
      · subst h1; simp; omega
      · by_cases h2 : a = 2
        · subst h2; simp; omega
        · simp [Ne.symm h1, Ne.symm h2]; omega
  have h12 := hsplit B legB.pos
  have hcapB := legB.cap
  have h2c12 : 2 * n ≤ 4 * B.count 1 + 2 * B.count 2 + 3 * unitsP 2 c B := by
    unfold unitsP; unfold weightP at hcapB ⊢; rw [hc, hs] at *; omega
  let d := (x + 2 - unitsP 2 c B - 3 * B.count 1 + 3) / 4
  have hc1_lt : B.count 1 < t := by omega
  have hd_le : d ≤ B.count 2 := by dsimp [d, t] at hc1_lt ⊢; omega
  exact no_swap_pairBag h hA hB hApos bad hxA le_rfl hd_le
    (by dsimp [d]; omega)
    (by dsimp [d]; omega)
    (by dsimp [d]; omega)
    (by dsimp [d]; omega)

/-- No over-average row `A` and bad row `B` with `1 ∉ B` and `u_B ≥ 4` can coexist
in a `BestP 2 c s P` minimizer! -/
lemma no_over_avg_uB_ge4_no1 (hc : c = 3 * n + b) (hs : s = n + b) (hb : b ≤ n)
    (hK : 2 * (2 + k) ≤ n) (width : ∀ X ∈ P, ∀ x ∈ X, x ≤ k)
    (h : BestP 2 c s P) (hA : A ∈ P) (hB : B ∈ P)
    (over : s + c < A.sum + weightP 2 A) (bad : B.sum < s)
    (huB : 4 ≤ unitsP 2 c B) (hc1 : B.count 1 = 0) : False := by
  have legA := h.ok A hA
  have legB := h.ok B hB
  have hδu := over_avg_delta_ge_two hc hs legA over
  have hApos : s < A.sum := by omega
  have hAne : A ≠ 0 := by intro e; rw [e] at hApos; simp at hApos
  obtain ⟨x, hxA, hmin⟩ := exists_min_mem hAne
  have hx1 : 1 ≤ x := legA.pos x hxA
  have hxk : x ≤ k := width A hA x hxA
  -- T0 kills x ≤ 2.
  by_cases hx2 : x ≤ 2
  · exact no_direct_drop h hA hB bad hxA (by omega) (by omega)
  have hx3 : 3 ≤ x := by omega
  have hxδ : s + x ≤ A.sum := over_avg_min_le_delta hc hs hb hK legA hδu hx3 hxk hmin
  -- If u_B ≥ x + 2, T0 kills x directly.
  by_cases huB_big : x + 2 ≤ unitsP 2 c B
  · exact no_direct_drop h hA hB bad hxA hxδ huB_big
  -- Otherwise 4 ≤ u_B ≤ x + 1, so pairBag 0 d kills x if d ≤ B.count 2.
  let d := (x + 2 - unitsP 2 c B + 3) / 4
  by_cases hd_le : d ≤ B.count 2
  · exact no_swap_pairBag h hA hB hApos bad hxA (Nat.zero_le _) hd_le
      (by dsimp [d]; omega)
      (by dsimp [d]; omega)
      (by dsimp [d]; omega)
      (by dsimp [d]; omega)
  -- Otherwise 4 * B.count 2 ≤ x + 1 - u_B contradicts 3 * |B| ≤ B.sum + B.count 2.
  have h3 := card_le_sum_add_count2 legB.pos hc1
  have hcapB := legB.cap
  have hd_lt : B.count 2 < d := by omega
  dsimp [d] at hd_lt
  unfold unitsP at huB huB_big hd_lt
  unfold weightP at hcapB huB huB_big hd_lt
  rw [hc, hs] at *
  omega

/-- Helper: 3-row trade `A: -2, +1; D: +2, -1, -1; B: +1` (zero `u_A`, zero `u_D` needed!). -/
lemma no_three_row_2_11 (h : BestP 2 c s P) (hA : A ∈ P) (hB : B ∈ P) {D : Bag} (hD : D ∈ P)
    (hAB : A ≠ B) (hAD : A ≠ D) (hBD : B ≠ D)
    (hApos : s + 1 ≤ A.sum) (hDpos : s ≤ D.sum) (bad : B.sum < s)
    (h2A : 2 ∈ A) (h11D : 2 ≤ D.count 1) (huB : 3 ≤ unitsP 2 c B) : False := by
  obtain ⟨U, eA⟩ := Multiset.exists_cons_of_mem h2A
  obtain ⟨V, eD⟩ := extract_pairBag (B := D) (a := 2) (d := 0) h11D (Nat.zero_le _)
  have eD' : D = Multiset.replicate 2 1 + V := by simpa [pairBag] using eD
  have legA := h.ok A hA; have legB := h.ok B hB; have legD := h.ok D hD
  have posA := legA.pos; rw [eA, pos_cons] at posA
  have posD := legD.pos; rw [eD', pos_add] at posD
  have capA := legA.cap; rw [eA, weightP_cons] at capA
  have capD := legD.cap; rw [eD', weightP_add] at capD
  have hrep2w : weightP 2 (Multiset.replicate 2 1) = 6 := by
    simpa [pairBag] using pairBag_weight 2 2 0
  have hrep2s : (Multiset.replicate 2 1).sum = 2 := by simp
  rw [hrep2w] at capD
  unfold unitsP at huB
  refine three_row_subbag h hA hB hD hAB hAD hBD
    (A' := 1 ::ₘ U) (B' := 1 ::ₘ B) (D' := 2 ::ₘ V)
    ⟨pos_cons.mpr ⟨by omega, posA.2⟩, by rw [weightP_cons]; omega⟩
    ⟨pos_cons.mpr ⟨by omega, legB.pos⟩, by rw [weightP_cons]; omega⟩
    ⟨pos_cons.mpr ⟨by omega, posD.2⟩, by rw [weightP_cons]; omega⟩
    (by
      rw [eA, eD']
      simp [Multiset.replicate_succ]
      rw [Multiset.cons_swap 2 1, Multiset.cons_swap 2 1]) ?_
  simp only [lossP]
  rw [eA, Multiset.sum_cons] at hApos ⊢
  rw [eD', Multiset.sum_add, hrep2s] at hDpos ⊢
  simp only [Multiset.sum_cons]
  omega

/-- Helper: 3-row trade `A: -2; D: +2, -1; B: +1` (zero `u_A` needed, only `u_D ≥ 1, u_B ≥ 3`). -/
lemma no_three_row_2_1 (h : BestP 2 c s P) (hA : A ∈ P) (hB : B ∈ P) {D : Bag} (hD : D ∈ P)
    (hAB : A ≠ B) (hAD : A ≠ D) (hBD : B ≠ D)
    (hApos : s + 2 ≤ A.sum) (hDpos : s ≤ D.sum) (bad : B.sum < s)
    (h2A : 2 ∈ A) (h1D : 1 ∈ D) (huD : 1 ≤ unitsP 2 c D) (huB : 3 ≤ unitsP 2 c B) : False := by
  obtain ⟨U, eA⟩ := Multiset.exists_cons_of_mem h2A
  obtain ⟨V, eD⟩ := Multiset.exists_cons_of_mem h1D
  have legA := h.ok A hA; have legB := h.ok B hB; have legD := h.ok D hD
  have posA := legA.pos; rw [eA, pos_cons] at posA
  have posD := legD.pos; rw [eD, pos_cons] at posD
  have capA := legA.cap; rw [eA, weightP_cons] at capA
  have capD := legD.cap; rw [eD, weightP_cons] at capD
  unfold unitsP at huB huD
  rw [eD, weightP_cons] at huD
  refine three_row_subbag h hA hB hD hAB hAD hBD
    (A' := U) (B' := 1 ::ₘ B) (D' := 2 ::ₘ V)
    ⟨posA.2, by omega⟩
    ⟨pos_cons.mpr ⟨by omega, legB.pos⟩, by rw [weightP_cons]; omega⟩
    ⟨pos_cons.mpr ⟨by omega, posD.2⟩, by rw [weightP_cons]; omega⟩
    (by
      rw [eA, eD]
      simp
      rw [Multiset.cons_swap 2 1]) ?_
  simp only [lossP]
  rw [eA, Multiset.sum_cons] at hApos ⊢
  rw [eD, Multiset.sum_cons] at hDpos ⊢
  simp only [Multiset.sum_cons]
  omega

/-- No over-average row `A` and bad row `B` with `1 ∉ B` and `u_B = 3` can coexist
in a `BestP 2 c s P` minimizer when `y 4 ≤ y 3` and no bad row contains `1`. -/
lemma no_over_avg_uB_eq3_no1 (hc : c = 3 * n + b) (hs : s = n + b) (hb : b ≤ n)
    (hK : 2 * (2 + k) ≤ n) (width : ∀ X ∈ P, ∀ x ∈ X, x ≤ k)
    (h34 : P.sum.count 2 ≤ P.sum.count 1)
    (hno1_bad : ∀ D ∈ P, D.sum < s → D.count 1 = 0)
    (h : BestP 2 c s P) (hA : A ∈ P) (hB : B ∈ P)
    (over : s + c < A.sum + weightP 2 A) (bad : B.sum < s)
    (huB : unitsP 2 c B = 3) (hc1 : B.count 1 = 0) : False := by
  have legA := h.ok A hA
  have legB := h.ok B hB
  have hδu := over_avg_delta_ge_two hc hs legA over
  have hApos : s < A.sum := by omega
  have hAne : A ≠ 0 := by intro e; rw [e] at hApos; simp at hApos
  have h2B_le := two_card_le_sum_no1 legB.pos hc1
  have h3B := card_le_sum_add_count2 legB.pos hc1
  have hcapB := legB.cap
  have hc2B : n - 2 ≤ B.count 2 := by
    unfold unitsP at huB; unfold weightP at hcapB huB; rw [hc, hs] at *; omega
  obtain ⟨x, hxA, hmin⟩ := exists_min_mem hAne
  have hx1 : 1 ≤ x := legA.pos x hxA
  have hxk : x ≤ k := width A hA x hxA
  -- Rule out x = 1 via T0.
  by_cases hxeq1 : x = 1
  · subst hxeq1
    exact no_direct_drop h hA hB bad hxA (by omega) (by omega)
  -- If 2 ∉ A, then x ≥ 3 implies x ≤ δ_A, and pairBag 0 d (from B.count 2 ≥ n - 2) kills x!
  by_cases h2A : 2 ∉ A
  · have hx3 : 3 ≤ x := by
      by_contra! hlt3
      have : x = 2 := by omega
      exact h2A (this ▸ hxA)
    have hxδ : s + x ≤ A.sum := over_avg_min_le_delta hc hs hb hK legA hδu hx3 hxk hmin
    let d := (x + 2 - 3 + 3) / 4
    have hd_le : d ≤ B.count 2 := by dsimp [d]; omega
    exact no_swap_pairBag h hA hB hApos bad hxA (Nat.zero_le _) hd_le
      (by dsimp [d]; omega)
      (by dsimp [d]; omega)
      (by dsimp [d]; omega)
      (by dsimp [d]; omega)
  push Not at h2A
  -- Now 2 ∈ A, B.count 1 = 0, B.count 2 ≥ n - 2 ≥ 2, u_B = 3, η = 1.
  -- Every row D ∈ P satisfies D.count 1 ≤ D.count 2!
  have hAB : A ≠ B := by intro e; rw [e] at hApos; omega
  have hrow_le : ∀ D ∈ P, D.count 1 ≤ D.count 2 := by
    intro D hD
    by_cases h1D : D.count 1 = 0
    · omega
    have h1D_pos : 1 ≤ D.count 1 := by omega
    have h1D_mem : 1 ∈ D := Multiset.count_pos.mp h1D_pos
    have hDB : D ≠ B := by intro e; rw [e] at h1D_pos; omega
    have hDA : D ≠ A := by
      intro e; subst e
      exact no_direct_drop h hA hB bad h1D_mem (by omega) (by omega)
    have hDge : s ≤ D.sum := by
      by_contra! hltD
      have := hno1_bad D hD hltD
      omega
    have hDle : D.sum ≤ s := by
      by_contra! hgtD
      exact no_direct_drop h hD hB bad h1D_mem (by omega) (by omega)
    have hDeq : D.sum = s := by omega
    by_cases h2ones : 2 ≤ D.count 1
    · exact (no_three_row_2_11 h hA hB hD hAB hDA.symm hDB.symm (by omega) hDge bad h2A h2ones (by omega)).elim
    have h1eq : D.count 1 = 1 := by omega
    by_cases huD : 1 ≤ unitsP 2 c D
    · exact (no_three_row_2_1 h hA hB hD hAB hDA.symm hDB.symm (by omega) hDge bad h2A h1D_mem huD (by omega)).elim
    have huD0 : unitsP 2 c D = 0 := by omega
    have legD := h.ok D hD
    have hcapD := legD.cap
    have hbalD : D.sum ≤ 2 * D.card := by
      unfold unitsP at huD0; unfold weightP at hcapD huD0; rw [hc, hs] at *; omega
    have hc2D := count2_of_count1_one legD.pos h1eq hbalD
    have hcardD : D.card = n := by
      unfold unitsP at huD0; unfold weightP at hcapD huD0; rw [hc, hs] at *; omega
    omega
  -- Sum count 1 ≤ count 2 over P, strictly on B, contradicting h34!
  have hcnt : ∀ (v : ℕ) (Q : Pool), Q.sum.count v = (Q.map (fun X => X.count v)).sum := by
    intro v Q
    induction Q using Multiset.induction_on with
    | empty => simp
    | cons X Q ih => simp [ih]
  have hle_sum : ∀ Q : Pool, (∀ X ∈ Q, X ∈ P) →
      (Q.map (fun X => X.count 1)).sum ≤ (Q.map (fun X => X.count 2)).sum := by
    intro Q hQ
    induction Q using Multiset.induction_on with
    | empty => simp
    | cons X Q ih =>
      have hX := hrow_le X (hQ X (by simp))
      have hQ' := ih (fun Y hY => hQ Y (by simp [hY]))
      simp only [Multiset.map_cons, Multiset.sum_cons]
      omega
  obtain ⟨R, eP⟩ := Multiset.exists_cons_of_mem hB
  have hR := hle_sum R (fun Y hY => by rw [eP]; simp [hY])
  rw [hcnt 1 P, hcnt 2 P, eP, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_cons, Multiset.sum_cons] at h34
  omega

/-- Extract `r` copies of `v` from `X` when `r ≤ X.count v`. -/
lemma extract_rep {X : Bag} {v r : ℕ} (hr : r ≤ X.count v) :
    ∃ W, X = Multiset.replicate r v + W := by
  induction r generalizing X with
  | zero => exact ⟨X, by simp⟩
  | succ r ih =>
    have hv : v ∈ X := Multiset.count_pos.mp (by omega)
    obtain ⟨X', e⟩ := Multiset.exists_cons_of_mem hv
    rw [e, Multiset.count_cons_self] at hr
    obtain ⟨W, hW⟩ := ih (X := X') (by omega)
    exact ⟨W, by rw [e, hW, Multiset.replicate_succ, Multiset.cons_add]⟩

/-- Helper: every `W ≥ 6` can be written as `3 * a + 4 * d = W` with `a ≤ 3`. -/
lemma rep_34 (W : ℕ) (hW : 6 ≤ W) : ∃ a d : ℕ, a ≤ 3 ∧ 3 * a + 4 * d = W := by
  have hmod : W % 4 = 0 ∨ W % 4 = 1 ∨ W % 4 = 2 ∨ W % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · exact ⟨0, W / 4, by omega, by omega⟩
  · exact ⟨3, (W - 9) / 4, by omega, by omega⟩
  · exact ⟨2, (W - 6) / 4, by omega, by omega⟩
  · exact ⟨1, (W - 3) / 4, by omega, by omega⟩

/-- Helper: bag of `{1, 2}` has `2 * X.card ≤ X.sum + X.count 1`. -/
lemma two_card_le_sum_add_count1 {X : Bag} (hpos : Pos X) :
    2 * X.card ≤ X.sum + X.count 1 := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons a R ih =>
    obtain ⟨ha, hR⟩ := pos_cons.mp hpos
    have := ih hR
    rw [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons]
    by_cases h1 : a = 1
    · subst h1; simp; omega
    · simp [Ne.symm h1]; omega

/-- Helper: any `X` with `X.sum ≥ X.card + 6` and `max X ≤ 3` contains `{2,2,2}`, `{3,2}`, or `{3,3}`. -/
lemma has_small_pattern {X : Bag} (hpos : Pos X) (hle3 : ∀ x ∈ X, x ≤ 3)
    (hgap : X.card + 5 ≤ X.sum) :
    3 ≤ X.count 2 ∨ (1 ≤ X.count 3 ∧ 1 ≤ X.count 2) ∨ 2 ≤ X.count 3 := by
  have hcnt : ∀ Y : Bag, Pos Y → (∀ x ∈ Y, x ≤ 3) →
      Y.sum = Y.card + Y.count 2 + 2 * Y.count 3 := by
    intro Y hY h3
    induction Y using Multiset.induction_on with
    | empty => simp
    | cons a R ih =>
      obtain ⟨ha, hR⟩ := pos_cons.mp hY
      have ha3 := h3 a (by simp)
      have := ih hR (fun y hy => h3 y (by simp [hy]))
      rw [Multiset.sum_cons, Multiset.card_cons, Multiset.count_cons, Multiset.count_cons]
      have : a = 1 ∨ a = 2 ∨ a = 3 := by omega
      rcases this with rfl | rfl | rfl <;> simp <;> omega
  have heq := hcnt X hpos hle3
  omega

/-- Helper (with `Pos D`): `D` rich and `D.sum ≥ s` implies `∃ q ∈ D, 2 ≤ q`. -/
lemma exists_ge2_of_rich_pos {D : Bag} (hc : c = 3 * n + b) (hs : s = n + b) (hb : b ≤ n)
    (hpos : Pos D) (hDpos : s ≤ D.sum) (hrich : 3 * D.count 1 < unitsP 2 c D) :
    ∃ q ∈ D, 2 ≤ q := by
  by_contra! hle1
  have h1 : ∀ X : Bag, Pos X → (∀ x ∈ X, x < 2) → X.count 1 = X.card ∧ X.sum = X.card := by
    intro X hX h2
    induction X using Multiset.induction_on with
    | empty => simp
    | cons a R ih =>
      obtain ⟨ha, hR⟩ := pos_cons.mp hX
      have ha2 := h2 a (by simp)
      have ha1 : a = 1 := by omega
      subst ha1
      obtain ⟨h1R, hSR⟩ := ih hR (fun y hy => h2 y (by simp [hy]))
      simp [h1R, hSR, add_comm]
  obtain ⟨hc1, hS1⟩ := h1 D hpos hle1
  unfold unitsP weightP at hrich
  rw [hc, hs] at *
  omega

/-- Direct `D` swap of `q ∈ D` with `1^t ⊆ B` (valid for `u_B ≤ 2` when `D.sum + t ≥ s + q`). -/
lemma no_donor_swap_ones (h : BestP 2 c s P) {D : Bag} (hD : D ∈ P) (hB : B ∈ P)
    (hDpos : s ≤ D.sum) (bad : B.sum < s)
    {q t : ℕ} (hq : q ∈ D) (ht : t ≤ B.count 1) (htq : t < q)
    (hDkeep : s + q ≤ D.sum + t)
    (hfitB : q + 2 ≤ 3 * t + unitsP 2 c B)
    (hfitD : 3 * t ≤ q + 2 + unitsP 2 c D) : False := by
  have hne : D ≠ B := by intro e; rw [e] at hDpos; omega
  obtain ⟨U, eD⟩ := Multiset.exists_cons_of_mem hq
  obtain ⟨V, eB⟩ := extract_rep ht
  have legD := h.ok D hD; have legB := h.ok B hB
  have posD := legD.pos; rw [eD, pos_cons] at posD
  have posB := legB.pos; rw [eB, pos_add] at posB
  have capD := legD.cap; rw [eD, weightP_cons] at capD
  have capB := legB.cap; rw [eB, weightP_add] at capB
  have htw : weightP 2 (Multiset.replicate t 1) = 3 * t := by
    simpa [pairBag] using pairBag_weight 2 t 0
  have hts : (Multiset.replicate t 1).sum = t := by simp
  rw [htw] at capB
  unfold unitsP at hfitB hfitD
  rw [eD, weightP_cons] at hfitD
  rw [eB, weightP_add, htw] at hfitB
  refine swap_subbag h hD hB hne (S := {q}) (T := Multiset.replicate t 1) (U := U) (V := V)
    (by rw [eD, Multiset.singleton_add]) eB
    ⟨pos_add.mpr ⟨by simpa [pairBag] using pairBag_pos t 0, posD.2⟩,
      by rw [weightP_add, htw]; omega⟩
    ⟨by rw [Multiset.singleton_add, pos_cons]; exact ⟨posD.1, posB.2⟩,
      by rw [Multiset.singleton_add, weightP_cons]; omega⟩ ?_
  simp only [lossP]
  rw [eD, Multiset.sum_cons] at hDkeep ⊢
  rw [eB, Multiset.sum_add, hts] at bad ⊢
  simp only [Multiset.sum_add, hts, Multiset.singleton_add, Multiset.sum_cons]
  omega

/-- Master 3-row trade for `u_B = 0`, `D.count 2 ≥ d + 2`, `B.count 1 ≥ 3`:
`A: -q, -1^s0, +1^a, +2^d;  B: -1^3, +2^2;  D: +q, +1^{s0+3-a}, -2^{d+2}`. -/
lemma no_master_trade_uB0 (h : BestP 2 c s P) (hA : A ∈ P) (hB : B ∈ P) {D : Bag} (hD : D ∈ P)
    (hAB : A ≠ B) (hAD : A ≠ D) (hBD : B ≠ D)
    (hDpos : s ≤ D.sum) (bad : B.sum < s)
    {q s0 a d : ℕ} (hq : q ∈ A) (hs0 : s0 ≤ (A.erase q).count 1)
    (ha : a ≤ 3) (h2D : d + 2 ≤ D.count 2) (h1B : 3 ≤ B.count 1)
    (huD : 1 ≤ unitsP 2 c D)
    (hwt : 3 * a + 4 * d ≤ q + 2 + 3 * s0 + unitsP 2 c A)
    (hwt_lb : q + 2 + 3 * s0 ≤ 3 * a + 4 * d)
    (hAkeep : s + q + s0 ≤ A.sum + a + 2 * d)
    (hAdrop : a + 2 * d < q + s0) : False := by
  obtain ⟨W, eW⟩ := Multiset.exists_cons_of_mem hq
  have herase : A.erase q = W := by rw [eW, Multiset.erase_cons_head]
  rw [herase] at hs0
  obtain ⟨U, eU⟩ := extract_rep hs0
  have eA : A = q ::ₘ (Multiset.replicate s0 1 + U) := by rw [eW, eU]
  obtain ⟨V, eB⟩ := extract_rep h1B
  obtain ⟨Z, eD⟩ := extract_rep h2D
  have legA := h.ok A hA; have legB := h.ok B hB; have legD := h.ok D hD
  have posA := legA.pos; rw [eA, pos_cons] at posA
  have posU : Pos U := (pos_add.mp posA.2).2
  have posB := legB.pos; rw [eB, pos_add] at posB
  have posD := legD.pos; rw [eD, pos_add] at posD
  have hrep1w (r : ℕ) : weightP 2 (Multiset.replicate r 1) = 3 * r := by
    simpa [pairBag] using pairBag_weight 2 r 0
  have hrep2w (r : ℕ) : weightP 2 (Multiset.replicate r 2) = 4 * r := by
    simpa [pairBag] using pairBag_weight 2 0 r
  have capA := legA.cap; rw [eA, weightP_cons, weightP_add, hrep1w] at capA
  have capB := legB.cap; rw [eB, weightP_add, hrep1w] at capB
  have capD := legD.cap; rw [eD, weightP_add, hrep2w] at capD
  unfold unitsP at huD hwt; rw [eA, weightP_cons, weightP_add, hrep1w] at hwt; rw [eD, weightP_add, hrep2w] at huD
  let A' := pairBag a d + U
  let B' := Multiset.replicate 2 2 + V
  let D' := q ::ₘ (pairBag (s0 + (3 - a)) 0 + Z)
  refine three_row_subbag h hA hB hD hAB hAD hBD (A' := A') (B' := B') (D' := D')
    ⟨pos_add.mpr ⟨pairBag_pos a d, posU⟩,
      by dsimp [A']; rw [weightP_add, pairBag_weight]; omega⟩
    ⟨pos_add.mpr ⟨by simpa [pairBag] using pairBag_pos 0 2, posB.2⟩,
      by change weightP 2 (Multiset.replicate 2 2 + V) ≤ c; rw [weightP_add, hrep2w 2]; omega⟩
    ⟨pos_cons.mpr ⟨posA.1, pos_add.mpr ⟨pairBag_pos _ 0, posD.2⟩⟩,
      by dsimp [D']; rw [weightP_cons, weightP_add, pairBag_weight]; omega⟩
    ?_ ?_
  · dsimp [A', B', D', pairBag]
    rw [eA, eB, eD]
    have h1eq : s0 + (3 - a) = (3 - a) + s0 := by omega
    rw [h1eq, Multiset.replicate_add]
    have ha_eq : a + (3 - a) = 3 := by omega
    rw [show Multiset.replicate 3 1 = Multiset.replicate a 1 + Multiset.replicate (3 - a) 1 by
      rw [← Multiset.replicate_add, ha_eq]]
    have hd_eq : d + 2 = 2 + d := by omega
    rw [hd_eq, Multiset.replicate_add]
    simp only [add_zero, Multiset.replicate_succ, Multiset.replicate_zero, ← Multiset.singleton_add]
    ac_rfl
  · simp only [lossP]
    dsimp [A', B', D']
    rw [eA, Multiset.sum_cons, Multiset.sum_add] at hAkeep ⊢
    rw [eB, Multiset.sum_add] at bad ⊢
    rw [eD, Multiset.sum_add] at hDpos ⊢
    simp only [Multiset.sum_cons, Multiset.sum_add, pairBag_sum,
      Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id, Multiset.sum_singleton] at *
    omega

/-- Master 3-row trade for `u_B = 1`, `D.count 2 ≥ d + 1`, `B.count 1 ≥ 1`:
handles `a ∈ {0, 1}` (no `u_D` needed) and `a ∈ {2, 3}` (reduces to `a - 2, d + 1`, needs `u_D ≥ 1`). -/
lemma no_master_trade_uB1 (h : BestP 2 c s P) (hA : A ∈ P) (hB : B ∈ P) {D : Bag} (hD : D ∈ P)
    (hAB : A ≠ B) (hAD : A ≠ D) (hBD : B ≠ D)
    (hDpos : s ≤ D.sum) (bad : B.sum < s)
    {q s0 a d : ℕ} (hq : q ∈ A) (hs0 : s0 ≤ (A.erase q).count 1)
    (ha : a ≤ 1) (h2D : d + 1 ≤ D.count 2) (h1B : 1 ≤ B.count 1)
    (huB : 1 ≤ unitsP 2 c B) (huD : 1 ≤ unitsP 2 c D)
    (hwt : 3 * a + 4 * d ≤ q + 2 + 3 * s0 + unitsP 2 c A)
    (hwt_lb : q + 2 + 3 * s0 ≤ 3 * a + 4 * d + 2)
    (hAkeep : s + q + s0 ≤ A.sum + a + 2 * d)
    (hAdrop : a + 2 * d < q + s0) : False := by
  obtain ⟨W, eW⟩ := Multiset.exists_cons_of_mem hq
  have herase : A.erase q = W := by rw [eW, Multiset.erase_cons_head]
  rw [herase] at hs0
  obtain ⟨U, eU⟩ := extract_rep hs0
  have eA : A = q ::ₘ (Multiset.replicate s0 1 + U) := by rw [eW, eU]
  obtain ⟨V, eB⟩ := extract_rep h1B
  obtain ⟨Z, eD⟩ := extract_rep h2D
  have legA := h.ok A hA; have legB := h.ok B hB; have legD := h.ok D hD
  have posA := legA.pos; rw [eA, pos_cons] at posA
  have posU : Pos U := (pos_add.mp posA.2).2
  have posB := legB.pos; rw [eB, pos_add] at posB
  have posD := legD.pos; rw [eD, pos_add] at posD
  have hrep1w (r : ℕ) : weightP 2 (Multiset.replicate r 1) = 3 * r := by
    simpa [pairBag] using pairBag_weight 2 r 0
  have hrep2w (r : ℕ) : weightP 2 (Multiset.replicate r 2) = 4 * r := by
    simpa [pairBag] using pairBag_weight 2 0 r
  have capA := legA.cap; rw [eA, weightP_cons, weightP_add, hrep1w] at capA
  have capB := legB.cap; rw [eB, weightP_add, hrep1w] at capB
  have capD := legD.cap; rw [eD, weightP_add, hrep2w] at capD
  unfold unitsP at huB huD hwt
  rw [eA, weightP_cons, weightP_add, hrep1w] at hwt
  rw [eB, weightP_add, hrep1w] at huB
  rw [eD, weightP_add, hrep2w] at huD
  let A' := pairBag a d + U
  let B' := 2 ::ₘ V
  let D' := q ::ₘ (pairBag (s0 + (1 - a)) 0 + Z)
  refine three_row_subbag h hA hB hD hAB hAD hBD (A' := A') (B' := B') (D' := D')
    ⟨pos_add.mpr ⟨pairBag_pos a d, posU⟩,
      by dsimp [A']; rw [weightP_add, pairBag_weight]; omega⟩
    ⟨pos_cons.mpr ⟨by omega, posB.2⟩,
      by dsimp [B']; rw [weightP_cons]; omega⟩
    ⟨pos_cons.mpr ⟨posA.1, pos_add.mpr ⟨pairBag_pos _ 0, posD.2⟩⟩,
      by dsimp [D']; rw [weightP_cons, weightP_add, pairBag_weight]; omega⟩
    ?_ ?_
  · dsimp [A', B', D', pairBag]
    rw [eA, eB, eD]
    have h1eq : s0 + (1 - a) = (1 - a) + s0 := by omega
    rw [h1eq, Multiset.replicate_add]
    have ha_eq : a + (1 - a) = 1 := by omega
    rw [show Multiset.replicate 1 1 = Multiset.replicate a 1 + Multiset.replicate (1 - a) 1 by
      rw [← Multiset.replicate_add, ha_eq]]
    have hd_eq : d + 1 = 1 + d := by omega
    rw [hd_eq, Multiset.replicate_add]
    simp only [add_zero, Multiset.replicate_one, ← Multiset.singleton_add]
    ac_rfl
  · simp only [lossP]
    dsimp [A', B', D']
    rw [eA, Multiset.sum_cons, Multiset.sum_add] at hAkeep ⊢
    rw [eB, Multiset.sum_add] at bad ⊢
    rw [eD, Multiset.sum_add] at hDpos ⊢
    simp only [Multiset.sum_cons, Multiset.sum_add, pairBag_sum,
      Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id] at *
    omega

/-- Generic `A: -q, -1^s0, +1^a, +2^d` trade when `u_B = 0, u_D ≥ 1, D.count 2 ≥ k, B.count 1 ≥ 3`
and `q ∈ A, 4 ≤ q ≤ k` (works for ALL `u_A ≥ 0`, `δ_A ≥ u_A + 2`). -/
lemma kill_q_ge4_uB0 (hc : c = 3 * n + b) (hs : s = n + b) (hb : b ≤ n)
    (h : BestP 2 c s P) (hA : A ∈ P) (hB : B ∈ P) {D : Bag} (hD : D ∈ P)
    (hAB : A ≠ B) (hAD : A ≠ D) (hBD : B ≠ D)
    (over : s + c < A.sum + weightP 2 A) (hDpos : s ≤ D.sum) (bad : B.sum < s)
    (huD : 1 ≤ unitsP 2 c D) (h1B : 3 ≤ B.count 1)
    {q : ℕ} (hq : q ∈ A) (hq4 : 4 ≤ q) (h2D : q ≤ D.count 2 + 1) : False := by
  have legA := h.ok A hA
  have hδu := over_avg_delta_ge_two hc hs legA over
  obtain ⟨W, eW⟩ := Multiset.exists_cons_of_mem hq
  have hWpos := (pos_cons.mp (eW ▸ legA.pos)).2
  have h2W := two_card_le_sum_add_count1 hWpos
  have hcapA := legA.cap
  have hWcard : W.card + 1 = A.card := by rw [eW, Multiset.card_cons]
  have hWsum : q + W.sum = A.sum := by rw [eW, Multiset.sum_cons]
  set dA := A.sum - s
  set uA := unitsP 2 c A
  have hs0_le : q - 2 - 2 * dA - uA ≤ (A.erase q).count 1 := by
    have herase : A.erase q = W := by rw [eW, Multiset.erase_cons_head]
    rw [herase]
    have hcard_pos : 1 ≤ A.card := by rw [← hWcard]; omega
    have hdA_eq : A.sum = s + dA := by dsimp [dA]; omega
    have hwtA : A.sum + 2 * A.card + uA = c := by
      dsimp [uA]; unfold unitsP; unfold weightP at hcapA ⊢; omega
    rw [hc, hs] at *; omega
  let s0 := q - 2 - 2 * dA - uA
  have hdu_eq : dA + uA = 2 * (n - A.card) := by
    have hwtA : A.sum + 2 * A.card + uA = c := by
      dsimp [uA]; unfold unitsP; unfold weightP at hcapA ⊢; omega
    have hdA_eq : A.sum = s + dA := by dsimp [dA]; omega
    rw [hc, hs] at *; omega
  have hparity : (dA + uA) % 2 = 0 := by omega
  have hdu : uA + 2 ≤ dA := by omega
  by_cases hs0_pos : 1 ≤ s0
  · let d := (q + 2 + 3 * s0 + uA) / 4
    have h4d : 4 * d = q + 2 + 3 * s0 + uA := by dsimp [d, s0]; omega
    exact no_master_trade_uB0 h hA hB hD hAB hAD hBD hDpos bad hq hs0_le (a := 0) (d := d)
      (Nat.zero_le _) (by dsimp [d, s0, dA] at h4d ⊢; omega) h1B huD
      (by dsimp [uA] at h4d; omega) (by omega)
      (by dsimp [s0, dA] at h4d ⊢; omega) (by dsimp [s0] at h4d ⊢; omega)
  · have hs0_0 : s0 = 0 := by omega
    let W := min (q + 2 + uA) (2 * q - 2)
    obtain ⟨a, d, ha3, hwt⟩ := rep_34 W (by dsimp [W]; omega)
    exact no_master_trade_uB0 h hA hB hD hAB hAD hBD hDpos bad hq (Nat.zero_le _)
      (a := a) (d := d) ha3 (by dsimp [W] at hwt; omega) h1B huD
      (by dsimp [W, uA] at hwt ⊢; omega) (by dsimp [W] at hwt; omega)
      (by dsimp [W, s0, dA, uA] at hs0_0 hwt hdu_eq hparity ⊢; omega)
      (by dsimp [W] at hwt; omega)

/-- Generic `A: -q, -1^s0, +1^{a'}, +2^{d'}` trade for `u_B = 1, u_D ≥ 1, D.count 2 ≥ k, B.count 1 ≥ 1`
and `q ∈ A, 4 ≤ q ≤ k` (works for ALL `u_A ≥ 0`, `δ_A ≥ u_A + 2`). -/
lemma kill_q_ge4_uB1 (hc : c = 3 * n + b) (hs : s = n + b) (hb : b ≤ n)
    (h : BestP 2 c s P) (hA : A ∈ P) (hB : B ∈ P) {D : Bag} (hD : D ∈ P)
    (hAB : A ≠ B) (hAD : A ≠ D) (hBD : B ≠ D)
    (over : s + c < A.sum + weightP 2 A) (hDpos : s ≤ D.sum) (bad : B.sum < s)
    (huB : 1 ≤ unitsP 2 c B) (huD : 1 ≤ unitsP 2 c D) (h1B : 1 ≤ B.count 1)
    {q : ℕ} (hq : q ∈ A) (hq4 : 4 ≤ q) (h2D : q ≤ D.count 2 + 1) : False := by
  have legA := h.ok A hA
  have hδu := over_avg_delta_ge_two hc hs legA over
  obtain ⟨W, eW⟩ := Multiset.exists_cons_of_mem hq
  have hWpos := (pos_cons.mp (eW ▸ legA.pos)).2
  have h2W := two_card_le_sum_add_count1 hWpos
  have hcapA := legA.cap
  have hWcard : W.card + 1 = A.card := by rw [eW, Multiset.card_cons]
  have hWsum : q + W.sum = A.sum := by rw [eW, Multiset.sum_cons]
  set dA := A.sum - s
  set uA := unitsP 2 c A
  have hs0_le : q - 2 - 2 * dA - uA ≤ (A.erase q).count 1 := by
    have herase : A.erase q = W := by rw [eW, Multiset.erase_cons_head]
    rw [herase]
    have hcard_pos : 1 ≤ A.card := by rw [← hWcard]; omega
    have hdA_eq : A.sum = s + dA := by dsimp [dA]; omega
    have hwtA : A.sum + 2 * A.card + uA = c := by
      dsimp [uA]; unfold unitsP; unfold weightP at hcapA ⊢; omega
    rw [hc, hs] at *; omega
  let s0 := q - 2 - 2 * dA - uA
  have hdu_eq : dA + uA = 2 * (n - A.card) := by
    have hwtA : A.sum + 2 * A.card + uA = c := by
      dsimp [uA]; unfold unitsP; unfold weightP at hcapA ⊢; omega
    have hdA_eq : A.sum = s + dA := by dsimp [dA]; omega
    rw [hc, hs] at *; omega
  have hparity : (dA + uA) % 2 = 0 := by omega
  have hdu : uA + 2 ≤ dA := by omega
  by_cases hs0_pos : 1 ≤ s0
  · let d := (q + 2 + 3 * s0 + uA) / 4
    have h4d : 4 * d = q + 2 + 3 * s0 + uA := by dsimp [d, s0]; omega
    exact no_master_trade_uB1 h hA hB hD hAB hAD hBD hDpos bad hq hs0_le (a := 0) (d := d)
      (Nat.zero_le _) (by dsimp [d, s0, dA] at h4d ⊢; omega) h1B huB huD
      (by dsimp [uA] at h4d; omega) (by omega)
      (by dsimp [s0, dA] at h4d ⊢; omega) (by dsimp [s0] at h4d ⊢; omega)
  · have hs0_0 : s0 = 0 := by omega
    let W := min (q + 2 + uA) (2 * q - 2)
    obtain ⟨a, d, ha3, hwt⟩ := rep_34 W (by dsimp [W]; omega)
    let a' := a % 2
    let d' := d + a / 2
    exact no_master_trade_uB1 h hA hB hD hAB hAD hBD hDpos bad hq (Nat.zero_le _)
      (a := a') (d := d') (by dsimp only [a']; omega) (by dsimp only [W, d'] at hwt ⊢; omega) h1B huB huD
      (by dsimp only [W, a', d', uA] at hwt ⊢; omega) (by dsimp only [W, a', d'] at hwt ⊢; omega)
      (by dsimp only [W, a', d', s0, dA, uA] at hs0_0 hwt hdu_eq hparity ⊢; omega)
      (by dsimp only [W, a', d'] at hwt ⊢; omega)

/-- Direct `D` swap of `q ∈ D` with `pairBag a d ⊆ B` (valid whenever `D.sum + a + 2d ≥ s + q`). -/
lemma no_donor_swap_pairBag (h : BestP 2 c s P) {D : Bag} (hD : D ∈ P) (hB : B ∈ P)
    (hDpos : s ≤ D.sum) (bad : B.sum < s)
    {q a d : ℕ} (hq : q ∈ D) (ha : a ≤ B.count 1) (hd : d ≤ B.count 2)
    (hlt : a + 2 * d < q) (hDkeep : s + q ≤ D.sum + a + 2 * d)
    (hfitB : q + 2 ≤ 3 * a + 4 * d + unitsP 2 c B)
    (hfitD : 3 * a + 4 * d ≤ q + 2 + unitsP 2 c D) : False := by
  have hne : D ≠ B := by intro e; rw [e] at hDpos; omega
  obtain ⟨U, eD⟩ := Multiset.exists_cons_of_mem hq
  obtain ⟨V, eB⟩ := extract_pairBag ha hd
  have legD := h.ok D hD; have legB := h.ok B hB
  have posD := legD.pos; rw [eD, pos_cons] at posD
  have posB := legB.pos; rw [eB, pos_add] at posB
  have capD := legD.cap; rw [eD, weightP_cons] at capD
  have capB := legB.cap; rw [eB, weightP_add, pairBag_weight] at capB
  unfold unitsP at hfitB hfitD
  rw [eD, weightP_cons] at hfitD
  rw [eB, weightP_add, pairBag_weight] at hfitB
  refine swap_subbag h hD hB hne (S := {q}) (T := pairBag a d) (U := U) (V := V)
    (by rw [eD, Multiset.singleton_add]) eB
    ⟨pos_add.mpr ⟨pairBag_pos a d, posD.2⟩,
      by rw [weightP_add, pairBag_weight]; omega⟩
    ⟨by rw [Multiset.singleton_add, pos_cons]; exact ⟨posD.1, posB.2⟩,
      by rw [Multiset.singleton_add, weightP_cons]; omega⟩ ?_
  simp only [lossP]
  rw [eD, Multiset.sum_cons] at hDkeep ⊢
  rw [eB, Multiset.sum_add, pairBag_sum] at bad ⊢
  simp only [Multiset.sum_add, pairBag_sum, Multiset.singleton_add, Multiset.sum_cons]
  omega

/-- Direct `D` swap of two entries `{q1, q2} ⊆ D` with `pairBag a d ⊆ B`
(used when `u_B = 0`, `u_D = 1`, and all entries of `D` are `≡ 2 mod 3`). -/
lemma no_donor_swap_two_pairBag (h : BestP 2 c s P) {D : Bag} (hD : D ∈ P) (hB : B ∈ P)
    (hDpos : s ≤ D.sum) (bad : B.sum < s)
    {q1 q2 a d : ℕ} {U : Bag} (eD : D = q1 ::ₘ q2 ::ₘ U)
    (ha : a ≤ B.count 1) (hd : d ≤ B.count 2)
    (hlt : a + 2 * d < q1 + q2) (hDkeep : s + q1 + q2 ≤ D.sum + a + 2 * d)
    (hfitB : q1 + q2 + 4 ≤ 3 * a + 4 * d + unitsP 2 c B)
    (hfitD : 3 * a + 4 * d ≤ q1 + q2 + 4 + unitsP 2 c D) : False := by
  have hne : D ≠ B := by intro e; rw [e] at hDpos; omega
  obtain ⟨V, eB⟩ := extract_pairBag ha hd
  have legD := h.ok D hD; have legB := h.ok B hB
  have posD := legD.pos; rw [eD, pos_cons, pos_cons] at posD
  have posB := legB.pos; rw [eB, pos_add] at posB
  have capD := legD.cap; rw [eD, weightP_cons, weightP_cons] at capD
  have capB := legB.cap; rw [eB, weightP_add, pairBag_weight] at capB
  unfold unitsP at hfitB hfitD
  rw [eD, weightP_cons, weightP_cons] at hfitD
  rw [eB, weightP_add, pairBag_weight] at hfitB
  refine swap_subbag h hD hB hne (S := q1 ::ₘ {q2}) (T := pairBag a d) (U := U) (V := V)
    (by rw [eD]; simp) eB
    ⟨pos_add.mpr ⟨pairBag_pos a d, posD.2.2⟩,
      by rw [weightP_add, pairBag_weight]; omega⟩
    ⟨pos_add.mpr ⟨pos_cons.mpr ⟨posD.1, pos_cons.mpr ⟨posD.2.1, fun _ h => by simp at h⟩⟩, posB.2⟩,
      by rw [weightP_add, weightP_cons, show weightP 2 ({q2} : Bag) = q2 + 2 by simp [weightP]]; omega⟩ ?_
  simp only [lossP]
  rw [eD, Multiset.sum_cons, Multiset.sum_cons] at hDkeep ⊢
  rw [eB, Multiset.sum_add, pairBag_sum] at bad ⊢
  simp only [Multiset.sum_add, pairBag_sum, Multiset.sum_cons, Multiset.sum_singleton]
  omega

/-- Helper: 3-row trade for `1 ∈ A`, `D.count 2 ≥ 2`, `u_D ≥ 4` (for `u_B = 0` or `u_B ≥ 1`):
`u_B = 0`: `A: -1; B: -1^3, +2^2; D: +1^4, -2^2`.
`u_B ≥ 1`: `A: -1; B: -1, +2; D: +1^2, -2`. -/
lemma no_A_1_D2 (h : BestP 2 c s P) (hA : A ∈ P) (hB : B ∈ P) {D : Bag} (hD : D ∈ P)
    (hAB : A ≠ B) (hAD : A ≠ D) (hBD : B ≠ D)
    (hApos : s + 1 ≤ A.sum) (hDpos : s ≤ D.sum) (bad : B.sum < s)
    (h1A : 1 ∈ A) (h2D : 2 ≤ D.count 2) (huD : 4 ≤ unitsP 2 c D)
    (hBinfo : 3 ≤ B.count 1 ∨ (1 ≤ unitsP 2 c B ∧ 1 ≤ B.count 1)) : False := by
  obtain ⟨U, eA⟩ := Multiset.exists_cons_of_mem h1A
  have legA := h.ok A hA; have legB := h.ok B hB; have legD := h.ok D hD
  have posA := legA.pos; rw [eA, pos_cons] at posA
  have capA := legA.cap; rw [eA, weightP_cons] at capA
  have hrep1w (r : ℕ) : weightP 2 (Multiset.replicate r 1) = 3 * r := by
    simpa [pairBag] using pairBag_weight 2 r 0
  have hrep2w (r : ℕ) : weightP 2 (Multiset.replicate r 2) = 4 * r := by
    simpa [pairBag] using pairBag_weight 2 0 r
  rcases hBinfo with h1B3 | ⟨huB1, h1B1⟩
  · obtain ⟨V, eB⟩ := extract_rep h1B3
    obtain ⟨Z, eD⟩ := extract_rep h2D
    have posB := legB.pos; rw [eB, pos_add] at posB
    have posD := legD.pos; rw [eD, pos_add] at posD
    have capB := legB.cap; rw [eB, weightP_add, hrep1w] at capB
    have capD := legD.cap; rw [eD, weightP_add, hrep2w] at capD
    unfold unitsP at huD; rw [eD, weightP_add, hrep2w] at huD
    refine three_row_subbag h hA hB hD hAB hAD hBD
      (A' := U) (B' := Multiset.replicate 2 2 + V) (D' := Multiset.replicate 4 1 + Z)
      ⟨posA.2, by omega⟩
      ⟨pos_add.mpr ⟨by simpa [pairBag] using pairBag_pos 0 2, posB.2⟩,
        by rw [weightP_add, hrep2w]; omega⟩
      ⟨pos_add.mpr ⟨by simpa [pairBag] using pairBag_pos 4 0, posD.2⟩,
        by rw [weightP_add, hrep1w]; omega⟩
      (by rw [eA, eB, eD]; simp [Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; ac_rfl) ?_
    simp only [lossP]
    rw [eA, Multiset.sum_cons] at hApos ⊢
    rw [eB, Multiset.sum_add] at bad ⊢
    rw [eD, Multiset.sum_add] at hDpos ⊢
    simp only [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id] at *
    omega
  · obtain ⟨V, eB⟩ := extract_rep h1B1
    obtain ⟨Z, eD⟩ := extract_rep (r := 1) (by omega : 1 ≤ D.count 2)
    have posB := legB.pos; rw [eB, pos_add] at posB
    have posD := legD.pos; rw [eD, pos_add] at posD
    have capB := legB.cap; rw [eB, weightP_add, hrep1w] at capB
    have capD := legD.cap; rw [eD, weightP_add, hrep2w] at capD
    unfold unitsP at huB1 huD
    rw [eB, weightP_add, hrep1w] at huB1
    rw [eD, weightP_add, hrep2w] at huD
    refine three_row_subbag h hA hB hD hAB hAD hBD
      (A' := U) (B' := 2 ::ₘ V) (D' := Multiset.replicate 2 1 + Z)
      ⟨posA.2, by omega⟩
      ⟨pos_cons.mpr ⟨by omega, posB.2⟩, by rw [weightP_cons]; omega⟩
      ⟨pos_add.mpr ⟨by simpa [pairBag] using pairBag_pos 2 0, posD.2⟩,
        by rw [weightP_add, hrep1w]; omega⟩
      (by rw [eA, eB, eD]; simp [Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; ac_rfl) ?_
    simp only [lossP]
    rw [eA, Multiset.sum_cons] at hApos ⊢
    rw [eB, Multiset.sum_add] at bad ⊢
    rw [eD, Multiset.sum_add] at hDpos ⊢
    simp only [Multiset.sum_add, Multiset.sum_cons, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id] at *
    omega

/-- Helper: `A: -3, -3, +1^2, +2; B: -1^3, +2^2; D: +3^2, -2^3, +1` (`u_B = 0`, `u_D ≥ 1`). -/
lemma no_three_row_33_uB0 (h : BestP 2 c s P) (hA : A ∈ P) (hB : B ∈ P) {D : Bag} (hD : D ∈ P)
    (hAB : A ≠ B) (hAD : A ≠ D) (hBD : B ≠ D)
    (hApos : s + 2 ≤ A.sum) (hDpos : s ≤ D.sum) (bad : B.sum < s)
    (h3A : 2 ≤ A.count 3) (h1B : 3 ≤ B.count 1) (h2D : 3 ≤ D.count 2) (huD : 1 ≤ unitsP 2 c D) : False := by
  obtain ⟨U, eA⟩ := extract_rep h3A
  obtain ⟨V, eB⟩ := extract_rep h1B
  obtain ⟨Z, eD⟩ := extract_rep h2D
  have legA := h.ok A hA; have legB := h.ok B hB; have legD := h.ok D hD
  have posA := legA.pos; rw [eA, pos_add] at posA
  have posB := legB.pos; rw [eB, pos_add] at posB
  have posD := legD.pos; rw [eD, pos_add] at posD
  have hrep1w (r : ℕ) : weightP 2 (Multiset.replicate r 1) = 3 * r := by
    simpa [pairBag] using pairBag_weight 2 r 0
  have hrep2w (r : ℕ) : weightP 2 (Multiset.replicate r 2) = 4 * r := by
    simpa [pairBag] using pairBag_weight 2 0 r
  have hrep3w (r : ℕ) : weightP 2 (Multiset.replicate r 3) = 5 * r := by
    have : ∀ m, weightP 2 (Multiset.replicate m 3) = 5 * m := by
      intro m; induction m with
      | zero => simp [weightP]
      | succ m ih => rw [Multiset.replicate_succ, weightP_cons, ih]; omega
    exact this r
  have capA := legA.cap; rw [eA, weightP_add, hrep3w] at capA
  have capB := legB.cap; rw [eB, weightP_add, hrep1w] at capB
  have capD := legD.cap; rw [eD, weightP_add, hrep2w] at capD
  unfold unitsP at huD; rw [eD, weightP_add, hrep2w] at huD
  refine three_row_subbag h hA hB hD hAB hAD hBD
    (A' := pairBag 2 1 + U) (B' := Multiset.replicate 2 2 + V) (D' := 1 ::ₘ (Multiset.replicate 2 3 + Z))
    ⟨pos_add.mpr ⟨pairBag_pos 2 1, posA.2⟩, by rw [weightP_add, pairBag_weight]; omega⟩
    ⟨pos_add.mpr ⟨by simpa [pairBag] using pairBag_pos 0 2, posB.2⟩, by rw [weightP_add, hrep2w]; omega⟩
    ⟨pos_cons.mpr ⟨by omega, pos_add.mpr ⟨by intro x hx; rw [(Multiset.mem_replicate.mp hx).2]; omega, posD.2⟩⟩,
      by rw [weightP_cons, weightP_add, hrep3w]; omega⟩
    (by rw [eA, eB, eD]; simp [pairBag, Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; ac_rfl) ?_
  simp only [lossP]
  rw [eA, Multiset.sum_add] at hApos ⊢
  rw [eB, Multiset.sum_add] at bad ⊢
  rw [eD, Multiset.sum_add] at hDpos ⊢
  simp only [Multiset.sum_add, Multiset.sum_cons, pairBag_sum, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id] at *
  omega

/-- Helper: `A: -3, +2; B: -1, +2; D: +3, -2^2, +1` (`u_B ≥ 1`, zero `u_A`, zero `u_D`!). -/
lemma no_three_row_3_2_uB1 (h : BestP 2 c s P) (hA : A ∈ P) (hB : B ∈ P) {D : Bag} (hD : D ∈ P)
    (hAB : A ≠ B) (hAD : A ≠ D) (hBD : B ≠ D)
    (hApos : s + 1 ≤ A.sum) (hDpos : s ≤ D.sum) (bad : B.sum < s)
    (h3A : 3 ∈ A) (h1B : 1 ≤ B.count 1) (huB : 1 ≤ unitsP 2 c B) (h2D : 2 ≤ D.count 2) : False := by
  obtain ⟨U, eA⟩ := Multiset.exists_cons_of_mem h3A
  obtain ⟨V, eB⟩ := extract_rep h1B
  obtain ⟨Z, eD⟩ := extract_rep h2D
  have legA := h.ok A hA; have legB := h.ok B hB; have legD := h.ok D hD
  have posA := legA.pos; rw [eA, pos_cons] at posA
  have posB := legB.pos; rw [eB, pos_add] at posB
  have posD := legD.pos; rw [eD, pos_add] at posD
  have hrep1w (r : ℕ) : weightP 2 (Multiset.replicate r 1) = 3 * r := by
    simpa [pairBag] using pairBag_weight 2 r 0
  have hrep2w (r : ℕ) : weightP 2 (Multiset.replicate r 2) = 4 * r := by
    simpa [pairBag] using pairBag_weight 2 0 r
  have capA := legA.cap; rw [eA, weightP_cons] at capA
  have capB := legB.cap; rw [eB, weightP_add, hrep1w] at capB
  have capD := legD.cap; rw [eD, weightP_add, hrep2w] at capD
  unfold unitsP at huB; rw [eB, weightP_add, hrep1w] at huB
  refine three_row_subbag h hA hB hD hAB hAD hBD
    (A' := 2 ::ₘ U) (B' := 2 ::ₘ V) (D' := 1 ::ₘ 3 ::ₘ Z)
    ⟨pos_cons.mpr ⟨by omega, posA.2⟩, by rw [weightP_cons]; omega⟩
    ⟨pos_cons.mpr ⟨by omega, posB.2⟩, by rw [weightP_cons]; omega⟩
    ⟨pos_cons.mpr ⟨by omega, pos_cons.mpr ⟨by omega, posD.2⟩⟩, by rw [weightP_cons, weightP_cons]; omega⟩
    (by rw [eA, eB, eD]; simp [Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; ac_rfl) ?_
  simp only [lossP]
  rw [eA, Multiset.sum_cons] at hApos ⊢
  rw [eB, Multiset.sum_add] at bad ⊢
  rw [eD, Multiset.sum_add] at hDpos ⊢
  simp only [Multiset.sum_cons, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id] at *
  omega

/-- Helper: `A: -S, +1^{a1}, +2^{a2}` directly against `B` (`pairBag a1 a2 ⊆ B`, `wt` exact, `sum - 2`). -/
lemma no_swap_subbag_exact (h : BestP 2 c s P) (hA : A ∈ P) (hB : B ∈ P)
    (hApos : s + 2 ≤ A.sum) (bad : B.sum < s)
    {S U : Bag} {a1 a2 : ℕ} (eA : A = S + U) (h1B : a1 ≤ B.count 1) (h2B : a2 ≤ B.count 2)
    (hwt : weightP 2 S = 3 * a1 + 4 * a2) (hsum : S.sum = a1 + 2 * a2 + 2) : False := by
  have hne : A ≠ B := by intro e; rw [e] at hApos; omega
  obtain ⟨V, eB⟩ := extract_pairBag h1B h2B
  have legA := h.ok A hA; have legB := h.ok B hB
  have posA := legA.pos; rw [eA, pos_add] at posA
  have posB := legB.pos; rw [eB, pos_add] at posB
  have capA := legA.cap; rw [eA, weightP_add] at capA
  have capB := legB.cap; rw [eB, weightP_add, pairBag_weight] at capB
  refine swap_subbag h hA hB hne (S := S) (T := pairBag a1 a2) (U := U) (V := V) eA eB
    ⟨pos_add.mpr ⟨pairBag_pos a1 a2, posA.2⟩, by rw [weightP_add, pairBag_weight]; omega⟩
    ⟨pos_add.mpr ⟨posA.1, posB.2⟩, by rw [weightP_add]; omega⟩ ?_
  simp only [lossP]
  rw [eA, Multiset.sum_add] at hApos ⊢
  rw [eB, Multiset.sum_add, pairBag_sum] at bad ⊢
  simp only [Multiset.sum_add, pairBag_sum]
  omega

/-- Clean 3-row trade `A: -x, +pairBag a0 d0; B: -pairBag a d, +q; D: +x, -pairBag a0 d0, -q, +pairBag a d`. -/
lemma no_three_row_adb (h : BestP 2 c s P) (hA : A ∈ P) (hB : B ∈ P) {D : Bag} (hD : D ∈ P)
    (hAB : A ≠ B) (hAD : A ≠ D) (hBD : B ≠ D) (bad : B.sum < s)
    {x q a0 d0 a d : ℕ} {Z : Bag}
    (hxA : x ∈ A) (eD : D = q ::ₘ (pairBag a0 d0 + Z))
    (haB : a ≤ B.count 1) (hdB : d ≤ B.count 2)
    (hAkeep : s + x ≤ A.sum + a0 + 2 * d0) (hAdrop : a0 + 2 * d0 < x)
    (hAfit : 3 * a0 + 4 * d0 ≤ x + 2 + unitsP 2 c A)
    (hBgain : a + 2 * d < q) (hBfit : q + 2 ≤ 3 * a + 4 * d + unitsP 2 c B)
    (hDkeep : s + a0 + 2 * d0 + q ≤ D.sum + x + a + 2 * d)
    (hDfit : (x + 2) + (3 * a + 4 * d) ≤ (3 * a0 + 4 * d0) + (q + 2) + unitsP 2 c D) : False := by
  obtain ⟨U, eA⟩ := Multiset.exists_cons_of_mem hxA
  obtain ⟨V, eB⟩ := extract_pairBag haB hdB
  have legA := h.ok A hA; have legB := h.ok B hB; have legD := h.ok D hD
  have posA := legA.pos; rw [eA, pos_cons] at posA
  have posB := legB.pos; rw [eB, pos_add] at posB
  have posD := legD.pos; rw [eD, pos_cons, pos_add] at posD
  have capA := legA.cap; rw [eA, weightP_cons] at capA
  have capB := legB.cap; rw [eB, weightP_add, pairBag_weight] at capB
  have capD := legD.cap; rw [eD, weightP_cons, weightP_add, pairBag_weight] at capD
  unfold unitsP at hAfit hBfit hDfit
  rw [eA, weightP_cons] at hAfit
  rw [eB, weightP_add, pairBag_weight] at hBfit
  rw [eD, weightP_cons, weightP_add, pairBag_weight] at hDfit
  refine three_row_subbag h hA hB hD hAB hAD hBD
    (A' := pairBag a0 d0 + U) (B' := q ::ₘ V) (D' := x ::ₘ (pairBag a d + Z))
    ⟨pos_add.mpr ⟨pairBag_pos a0 d0, posA.2⟩, by rw [weightP_add, pairBag_weight]; omega⟩
    ⟨pos_cons.mpr ⟨posD.1, posB.2⟩, by rw [weightP_cons]; omega⟩
    ⟨pos_cons.mpr ⟨posA.1, pos_add.mpr ⟨pairBag_pos a d, posD.2.2⟩⟩,
      by rw [weightP_cons, weightP_add, pairBag_weight]; omega⟩
    (by rw [eA, eB, eD]; simp only [← Multiset.singleton_add]; ac_rfl) ?_
  simp only [lossP]
  rw [eA, Multiset.sum_cons] at hAkeep ⊢
  rw [eB, Multiset.sum_add, pairBag_sum] at bad ⊢
  rw [eD, Multiset.sum_cons, Multiset.sum_add, pairBag_sum] at hDkeep ⊢
  simp only [Multiset.sum_add, Multiset.sum_cons, pairBag_sum]
  omega

/-- Extract `pairBag a0 d0` from `D.erase q` when `a0 ≤ (D.erase q).count 1` and `d0 ≤ (D.erase q).count 2`. -/
lemma extract_from_erase {D : Bag} {q a0 d0 : ℕ} (hq : q ∈ D)
    (h1 : a0 ≤ (D.erase q).count 1) (h2 : d0 ≤ (D.erase q).count 2) :
    ∃ Z, D = q ::ₘ (pairBag a0 d0 + Z) := by
  obtain ⟨W, eW⟩ := Multiset.exists_cons_of_mem hq
  rw [eW, Multiset.erase_cons_head] at h1 h2
  obtain ⟨Z, eZ⟩ := extract_pairBag h1 h2
  exact ⟨Z, by rw [eW, eZ]⟩

/-- Helper: `A: -3, +1; B: -1^3, +2^2; D: +3, -2^2, +1^2` (`u_B = 0`, `c1B ≥ 3`, `c2D ≥ 2`, `u_D ≥ 3`). -/
lemma no_three_row_3_uB0 (h : BestP 2 c s P) (hA : A ∈ P) (hB : B ∈ P) {D : Bag} (hD : D ∈ P)
    (hAB : A ≠ B) (hAD : A ≠ D) (hBD : B ≠ D)
    (hApos : s + 2 ≤ A.sum) (hDpos : s ≤ D.sum) (bad : B.sum < s)
    (h3A : 3 ∈ A) (h1B : 3 ≤ B.count 1) (h2D : 2 ≤ D.count 2) (huD : 3 ≤ unitsP 2 c D) : False := by
  obtain ⟨U, eA⟩ := Multiset.exists_cons_of_mem h3A
  obtain ⟨V, eB⟩ := extract_rep h1B
  obtain ⟨Z, eD⟩ := extract_rep h2D
  have legA := h.ok A hA; have legB := h.ok B hB; have legD := h.ok D hD
  have posA := legA.pos; rw [eA, pos_cons] at posA
  have posB := legB.pos; rw [eB, pos_add] at posB
  have posD := legD.pos; rw [eD, pos_add] at posD
  have hrep1w (r : ℕ) : weightP 2 (Multiset.replicate r 1) = 3 * r := by
    simpa [pairBag] using pairBag_weight 2 r 0
  have hrep2w (r : ℕ) : weightP 2 (Multiset.replicate r 2) = 4 * r := by
    simpa [pairBag] using pairBag_weight 2 0 r
  have capA := legA.cap; rw [eA, weightP_cons] at capA
  have capB := legB.cap; rw [eB, weightP_add, hrep1w] at capB
  have capD := legD.cap; rw [eD, weightP_add, hrep2w] at capD
  unfold unitsP at huD; rw [eD, weightP_add, hrep2w] at huD
  refine three_row_subbag h hA hB hD hAB hAD hBD
    (A' := 1 ::ₘ U) (B' := Multiset.replicate 2 2 + V) (D' := 3 ::ₘ (Multiset.replicate 2 1 + Z))
    ⟨pos_cons.mpr ⟨by omega, posA.2⟩, by rw [weightP_cons]; omega⟩
    ⟨pos_add.mpr ⟨by simpa [pairBag] using pairBag_pos 0 2, posB.2⟩,
      by rw [weightP_add, hrep2w 2]; omega⟩
    ⟨pos_cons.mpr ⟨by omega, pos_add.mpr ⟨by simpa [pairBag] using pairBag_pos 2 0, posD.2⟩⟩,
      by rw [weightP_cons, weightP_add, hrep1w 2]; omega⟩
    (by rw [eA, eB, eD]; simp only [Multiset.replicate_succ, Multiset.replicate_zero, add_zero, ← Multiset.singleton_add]; ac_rfl) ?_
  simp only [lossP]
  rw [eA, Multiset.sum_cons] at hApos ⊢
  rw [eB, Multiset.sum_add] at bad ⊢
  rw [eD, Multiset.sum_add] at hDpos ⊢
  simp only [Multiset.sum_cons, Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id] at *
  omega

/-- Helper: `A: -2, +1; B: -1^3, +2^2; D: -2, +1^2` (`u_B = 0`, `c1B ≥ 3`, `2 ∈ D`, `u_D ≥ 2`). -/
lemma no_three_row_2_uB0 (h : BestP 2 c s P) (hA : A ∈ P) (hB : B ∈ P) {D : Bag} (hD : D ∈ P)
    (hAB : A ≠ B) (hAD : A ≠ D) (hBD : B ≠ D)
    (hApos : s + 1 ≤ A.sum) (bad : B.sum < s)
    (h2A : 2 ∈ A) (h1B : 3 ≤ B.count 1) (h2D : 2 ∈ D) (huD : 2 ≤ unitsP 2 c D) : False := by
  obtain ⟨U, eA⟩ := Multiset.exists_cons_of_mem h2A
  obtain ⟨V, eB⟩ := extract_rep h1B
  obtain ⟨Z, eD⟩ := Multiset.exists_cons_of_mem h2D
  have legA := h.ok A hA; have legB := h.ok B hB; have legD := h.ok D hD
  have posA := legA.pos; rw [eA, pos_cons] at posA
  have posB := legB.pos; rw [eB, pos_add] at posB
  have posD := legD.pos; rw [eD, pos_cons] at posD
  have hrep1w (r : ℕ) : weightP 2 (Multiset.replicate r 1) = 3 * r := by
    simpa [pairBag] using pairBag_weight 2 r 0
  have hrep2w (r : ℕ) : weightP 2 (Multiset.replicate r 2) = 4 * r := by
    simpa [pairBag] using pairBag_weight 2 0 r
  have capA := legA.cap; rw [eA, weightP_cons] at capA
  have capB := legB.cap; rw [eB, weightP_add, hrep1w] at capB
  have capD := legD.cap; rw [eD, weightP_cons] at capD
  unfold unitsP at huD; rw [eD, weightP_cons] at huD
  refine three_row_subbag h hA hB hD hAB hAD hBD
    (A' := 1 ::ₘ U) (B' := Multiset.replicate 2 2 + V) (D' := Multiset.replicate 2 1 + Z)
    ⟨pos_cons.mpr ⟨by omega, posA.2⟩, by rw [weightP_cons]; omega⟩
    ⟨pos_add.mpr ⟨by simpa [pairBag] using pairBag_pos 0 2, posB.2⟩,
      by rw [weightP_add, hrep2w 2]; omega⟩
    ⟨pos_add.mpr ⟨by simpa [pairBag] using pairBag_pos 2 0, posD.2⟩,
      by rw [weightP_add, hrep1w 2]; omega⟩
    (by rw [eA, eB, eD]; simp only [Multiset.replicate_succ, Multiset.replicate_zero, add_zero, ← Multiset.singleton_add]; ac_rfl) ?_
  simp only [lossP]
  rw [eA, Multiset.sum_cons] at hApos ⊢
  rw [eB, Multiset.sum_add] at bad ⊢
  rw [eD, Multiset.sum_cons]
  simp only [Multiset.sum_cons, Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id] at *
  omega

/-- Universal `pairBag` selector for `B` (`u_B ≤ 2`, `c1B ≥ 1`, `c1B + 2*c2B ≥ q - 1`, `u_B = 0 → c1B ≥ 4`):
picks `(a, d)` in `B` with `needS ≤ a + 2*d < q`, `q + 2 ≤ 3*a + 4*d + u_B`, and `3*a + 4*d ≤ max (q + 4) (3 * needS)`. -/
lemma exists_pairBag_range {c1B c2B uB q needS : ℕ}
    (huB : uB ≤ 2) (hc1B : 1 ≤ c1B) (h12b : q - 1 ≤ c1B + 2 * c2B)
    (hzero : uB = 0 → 4 ≤ c1B) (hq3 : 3 ≤ q) (hneed : needS < q) :
    ∃ a d : ℕ, a ≤ c1B ∧ d ≤ c2B ∧ needS ≤ a + 2 * d ∧ a + 2 * d < q ∧
      q + 2 ≤ 3 * a + 4 * d + uB ∧ 3 * a + 4 * d ≤ max (q + 4) (3 * needS) := by
  by_cases hqeq3 : q = 3
  · subst hqeq3
    by_cases hu0 : uB = 0
    · have := hzero hu0; exact ⟨2, 0, by omega, Nat.zero_le _, by omega, by omega, by omega, by omega⟩
    · by_cases hc12 : 2 ≤ c1B
      · exact ⟨2, 0, hc12, Nat.zero_le _, by omega, by omega, by omega, by omega⟩
      · exact ⟨0, 1, Nat.zero_le _, by omega, by omega, by omega, by omega, by omega⟩
  have hq4 : 4 ≤ q := by omega
  let t := (q + 2 - uB + 2) / 3
  have ht_spec : q + 2 ≤ 3 * t + uB ∧ 3 * t ≤ q + 4 - uB ∧ t < q := by dsimp [t]; omega
  let smin := max needS t
  by_cases hsmin : smin ≤ c1B
  · exact ⟨smin, 0, hsmin, Nat.zero_le _, by omega, by omega, by omega, by omega⟩
  by_cases hneed_le : needS ≤ c1B
  · have hlt_t : c1B < t := by
      have hlt : c1B < max needS t := lt_of_not_ge hsmin
      rcases lt_max_iff.mp hlt with h1 | h2
      · omega
      · exact h2
    by_cases hu0 : uB = 0
    · have hc4 := hzero hu0
      have hlt3 : 3 * c1B < q + 2 := by dsimp [t] at hlt_t; omega
      let a := if (q + 2 - 3 * c1B) % 4 = 1 then c1B - 1 else c1B
      let d := (q + 2 - 3 * a + 3) / 4
      have h3a_lt : 3 * a < q + 2 := by dsimp [a]; split <;> omega
      have hwt_eq : q + 2 ≤ 3 * a + 4 * d ∧ 3 * a + 4 * d ≤ q + 4 := by
        dsimp [a, d]; split <;> omega
      have ha_le : a ≤ c1B := by dsimp [a]; split <;> omega
      have ha_ge : 3 ≤ a := by dsimp [a]; split <;> omega
      have hd_pos : 1 ≤ d := by omega
      have hsum_ge : needS ≤ a + 2 * d := by dsimp [a]; split <;> omega
      have hq_big : 8 ≤ q := by omega
      exact ⟨a, d, ha_le, by omega, hsum_ge, by omega, by omega,
        le_trans hwt_eq.2 (le_max_left _ _)⟩
    · have hu1 : 1 ≤ uB := by omega
      have h3c_lt : 3 * c1B < q + 2 - uB := by dsimp [t] at hlt_t; omega
      let d := (q + 2 - uB - 3 * c1B + 3) / 4
      have hwt_eq : q + 2 ≤ 3 * c1B + 4 * d + uB ∧ 3 * c1B + 4 * d ≤ q + 4 := by dsimp [d]; omega
      have hd_pos : 1 ≤ d := by omega
      exact ⟨c1B, d, le_rfl, by omega, by omega, by omega, by omega,
        le_trans hwt_eq.2 (le_max_left _ _)⟩
  · have hneed_gt : c1B < needS := by omega
    let d1 := (needS - c1B + 1) / 2
    have hd1_le : d1 ≤ c2B := by dsimp [d1]; omega
    let a1 := if c1B + 2 * d1 = needS then c1B else c1B - 1
    have ha1_le : a1 ≤ c1B := by dsimp [a1]; split <;> omega
    have hsum1 : a1 + 2 * d1 = needS := by dsimp [a1, d1]; split <;> omega
    by_cases hfit1 : q + 2 ≤ 3 * a1 + 4 * d1 + uB
    · exact ⟨a1, d1, ha1_le, hd1_le, by omega, by omega, hfit1, by omega⟩
    · -- Since 3*a1 + 4*d1 + uB < q + 2, we have 3*c1B < q + 2 - uB as well:
      have h3c_lt : 3 * c1B < q + 2 - uB := by
        have : 3 * c1B ≤ 3 * a1 + 4 * d1 := by omega
        omega
      by_cases hu0 : uB = 0
      · have hc4 := hzero hu0
        let a := if (q + 2 - 3 * c1B) % 4 = 1 then c1B - 1 else c1B
        let d := (q + 2 - 3 * a + 3) / 4
        have hwt_eq : q + 2 ≤ 3 * a + 4 * d ∧ 3 * a + 4 * d ≤ q + 4 := by
          dsimp [a, d]; split <;> omega
        have ha_le : a ≤ c1B := by dsimp [a]; split <;> omega
        have ha_ge : 3 ≤ a := by dsimp [a]; split <;> omega
        have hda : d1 + 1 ≤ d ∨ a1 ≤ a := by dsimp [a, a1]; split <;> split <;> omega
        have hd_gt : d1 ≤ d := by omega
        exact ⟨a, d, ha_le, by omega, by omega, by omega, by omega, by omega⟩
      · have hu1 : 1 ≤ uB := by omega
        let d := (q + 2 - uB - 3 * c1B + 3) / 4
        have hwt_eq : q + 2 ≤ 3 * c1B + 4 * d + uB ∧ 3 * c1B + 4 * d ≤ q + 4 := by dsimp [d]; omega
        have hd_gt : d1 ≤ d := by omega
        exact ⟨c1B, d, le_rfl, by omega, by omega, by omega, by omega, by omega⟩

/-- Helper: `sum ≥ c1 + 2*c2 + l * (card - c1 - c2)` when every entry `≥ 3` is `≥ l`. -/
lemma sum_lb_with_12 {X : Bag} {l : ℕ} (hpos : Pos X) (_hl : 3 ≤ l)
    (hge : ∀ x ∈ X, 3 ≤ x → l ≤ x) :
    l * X.card + X.count 1 + 2 * X.count 2 ≤ X.sum + l * (X.count 1 + X.count 2) := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons a R ih =>
    obtain ⟨ha, hR⟩ := pos_cons.mp hpos
    have hih := ih hR (fun y hy => hge y (by simp [hy]))
    rw [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons, Multiset.count_cons]
    by_cases h1 : a = 1
    · subst h1; simp; linarith
    · by_cases h2 : a = 2
      · subst h2; simp; linarith
      · have hal := hge a (by simp) (by omega)
        simp [Ne.symm h1, Ne.symm h2]; linarith

/-- Direct `D → B` swap (for `u_B ≤ 2`) via `1^t` or exact `pairBag a d`. -/
lemma no_donor_direct (hc : c = 3 * n + b) (hs : s = n + b) (hb : b ≤ n)
    (hK : 2 * (2 + k) ≤ n) (h : BestP 2 c s P) {D : Bag} (hD : D ∈ P) (hB : B ∈ P)
    (hDpos : s ≤ D.sum) (bad : B.sum < s) (huB : unitsP 2 c B ≤ 2)
    (huD1 : 1 ≤ unitsP 2 c D) {q : ℕ} (hq : q ∈ D) (hq2 : 2 ≤ q) (hqk : q ≤ k)
    (hq3 : 3 ≤ q ∨ 1 ≤ unitsP 2 c B)
    (hmod : q % 3 ≠ 2 ∨ 2 ≤ unitsP 2 c D ∨ 1 ≤ unitsP 2 c B)
    (hkeep : s + q ≤ D.sum + (q + 2 - unitsP 2 c B + 2) / 3) : False := by
  have legB := h.ok B hB
  have ⟨hc1B, _⟩ := bad_small_units_ones hc hs hb legB bad huB
  have ⟨h12a, _⟩ := bad_small_units_12 hc hs hb hK legB bad huB
  set t := (q + 2 - unitsP 2 c B + 2) / 3
  by_cases ht1 : t ≤ B.count 1
  · exact no_donor_swap_ones h hD hB hDpos bad hq ht1 (by dsimp [t]; omega) hkeep
      (by dsimp [t]; omega) (by dsimp [t]; omega)
  have ht_gt : B.count 1 < t := by omega
  by_cases huB0 : unitsP 2 c B = 0
  · have hc1B4 : 4 ≤ B.count 1 := (bad_zero_units hc hs hb legB bad huB0).2.2
    obtain ⟨a, d, ha3, hwt⟩ := rep_34 (q + 2) (by dsimp [t] at ht_gt; omega)
    have hd_le : d ≤ B.count 2 := by dsimp [t] at ht_gt; omega
    have hlt_q : a + 2 * d < q := by omega
    exact no_donor_swap_pairBag h hD hB hDpos bad hq (by omega) hd_le
      hlt_q (by dsimp [t] at hkeep ht_gt; omega) (by omega) (by omega)
  · have hmod4 : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
    have hpair : ∃ a d, a ≤ 1 ∧ d ≤ B.count 2 ∧ a + 2 * d < q ∧
        q + 2 ≤ 3 * a + 4 * d + unitsP 2 c B ∧ 3 * a + 4 * d ≤ q + 2 + unitsP 2 c D ∧
        t ≤ a + 2 * d := by
      by_cases huB1 : unitsP 2 c B = 1
      · rcases hmod4 with r0 | r1 | r2 | r3
        · exact ⟨1, q / 4, le_rfl, by dsimp [t] at ht_gt; omega,
            by dsimp [t] at ht_gt; omega, by omega, by omega, by dsimp [t]; omega⟩
        · exact ⟨1, (q - 1) / 4, le_rfl, by dsimp [t] at ht_gt; omega,
            by dsimp [t] at ht_gt; omega, by omega, by omega, by dsimp [t]; omega⟩
        · exact ⟨0, (q + 2) / 4, by omega, by dsimp [t] at ht_gt; omega,
            by dsimp [t] at ht_gt; omega, by omega, by omega, by dsimp [t]; omega⟩
        · exact ⟨0, (q + 1) / 4, by omega, by dsimp [t] at ht_gt; omega,
            by dsimp [t] at ht_gt; omega, by omega, by omega, by dsimp [t]; omega⟩
      · have huB2 : unitsP 2 c B = 2 := by omega
        rcases hmod4 with r0 | r1 | r2 | r3
        · exact ⟨0, q / 4, by omega, by dsimp [t] at ht_gt; omega,
            by dsimp [t] at ht_gt; omega, by omega, by omega, by dsimp [t]; omega⟩
        · exact ⟨1, (q - 1) / 4, le_rfl, by dsimp [t] at ht_gt; omega,
            by dsimp [t] at ht_gt; omega, by omega, by omega, by dsimp [t]; omega⟩
        · exact ⟨0, (q + 2) / 4, by omega, by dsimp [t] at ht_gt; omega,
            by dsimp [t] at ht_gt; omega, by omega, by omega, by dsimp [t]; omega⟩
        · exact ⟨1, (q - 3) / 4, le_rfl, by dsimp [t] at ht_gt; omega,
            by dsimp [t] at ht_gt; omega, by omega, by omega, by dsimp [t]; omega⟩
    obtain ⟨a, d, ha1, hd, hlt, hfb, hfd, hta⟩ := hpair
    exact no_donor_swap_pairBag h hD hB hDpos bad hq (by omega) hd hlt (by omega) hfb hfd

/-- Helper: kill `A, B, D` (pairwise distinct) when `u_B ≤ 2`, `1 ≤ u_D`, and `k ≤ D.count 2`. -/
lemma no_A_D_c2D_big (hc : c = 3 * n + b) (hs : s = n + b) (hb1 : 1 ≤ b) (hb : b ≤ n)
    (width : ∀ X ∈ P, ∀ x ∈ X, x ≤ k)
    (h : BestP 2 c s P) (hA : A ∈ P) (hB : B ∈ P) {D : Bag} (hD : D ∈ P)
    (hAB : A ≠ B) (hAD : A ≠ D) (hBD : B ≠ D)
    (over : s + c < A.sum + weightP 2 A) (hDpos : s ≤ D.sum) (bad : B.sum < s)
    (huB : unitsP 2 c B ≤ 2) (huD1 : 1 ≤ unitsP 2 c D) (hc2D_big : k ≤ D.count 2) : False := by
  have legA := h.ok A hA; have legB := h.ok B hB
  have hδu := over_avg_delta_ge_two hc hs legA over
  have hApos : s < A.sum := by omega
  have ⟨hc1B, _⟩ := bad_small_units_ones hc hs hb legB bad huB
  by_cases huB0 : unitsP 2 c B = 0
  · obtain ⟨hb3, _, hc1B4⟩ := bad_zero_units hc hs hb legB bad huB0
    by_cases hqA4 : ∃ q ∈ A, 4 ≤ q
    · obtain ⟨q, hq, hq4⟩ := hqA4
      exact kill_q_ge4_uB0 hc hs hb h hA hB hD hAB hAD hBD over hDpos bad huD1 (by omega) hq hq4
        (by have := width A hA q hq; omega)
    · push Not at hqA4
      have hgapA : A.card + 5 ≤ A.sum := by
        have hcapA := legA.cap; unfold weightP at hcapA; rw [hc, hs] at *; omega
      rcases has_small_pattern legA.pos (fun x hx => by have := hqA4 x hx; omega) hgapA with h222 | ⟨h3, h2⟩ | h33
      · obtain ⟨U, eU⟩ := extract_rep h222
        exact no_swap_subbag_exact h hA hB (by omega) bad (a1 := 4) (a2 := 0) eU hc1B4 (Nat.zero_le _)
          (by simpa [pairBag] using pairBag_weight 2 0 3) (by simp)
      · obtain ⟨W3, eW3⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp h3)
        have h2W3 : 2 ∈ W3 := by
          have := congrArg (Multiset.count 2) eW3; simp at this
          exact Multiset.count_pos.mp (by omega)
        obtain ⟨U3, eU3⟩ := Multiset.exists_cons_of_mem h2W3
        exact no_swap_subbag_exact h hA hB (by omega) bad (S := {3, 2}) (U := U3) (a1 := 3) (a2 := 0)
          (by rw [eW3, eU3]; simp [Multiset.insert_eq_cons]) (by omega) (Nat.zero_le _)
          (by unfold weightP; simp) (by decide)
      · have h3m : 3 ∈ A := Multiset.count_pos.mp (by omega)
        have hk3 : 3 ≤ k := width A hA 3 h3m
        exact no_three_row_33_uB0 h hA hB hD hAB hAD hBD (by omega) hDpos bad h33 (by omega) (by omega) huD1
  · have huB1 : 1 ≤ unitsP 2 c B := by omega
    by_cases hqA4 : ∃ q ∈ A, 4 ≤ q
    · obtain ⟨q, hq, hq4⟩ := hqA4
      exact kill_q_ge4_uB1 hc hs hb h hA hB hD hAB hAD hBD over hDpos bad huB1 huD1 hc1B hq hq4
        (by have := width A hA q hq; omega)
    · push Not at hqA4
      have h1mB : 1 ∈ B := Multiset.count_pos.mp hc1B
      by_cases h2A : 2 ∈ A
      · exact no_swap_one_gen h hA hB hApos bad h2A h1mB (by omega) (by omega) (by omega)
      have h3A : 3 ∈ A := by
        by_contra hno3
        have hall1 : ∀ y ∈ A, y = 1 := by
          intro y hy; have := legA.pos y hy; have := hqA4 y hy
          have : y ≠ 2 := fun e => h2A (e ▸ hy)
          have : y ≠ 3 := fun e => hno3 (e ▸ hy)
          omega
        have hsum1 : A.sum = A.card := by
          have : ∀ X : Bag, (∀ y ∈ X, y = 1) → X.sum = X.card := by
            intro X hX; induction X using Multiset.induction_on with
            | empty => simp
            | cons a R ih =>
              rw [hX a (by simp), Multiset.sum_cons, Multiset.card_cons, ih (fun z hz => hX z (by simp [hz]))]
              omega
          exact this A hall1
        have hcapA := legA.cap; unfold weightP at hcapA; rw [hc, hs] at *; omega
      have hk3 : 3 ≤ k := width A hA 3 h3A
      exact no_three_row_3_2_uB1 h hA hB hD hAB hAD hBD (by omega) hDpos bad h3A hc1B huB1 (by omega)

/-- Helper: kill `D` rich with `D = {1^{c1D}, 2^{c2D}}` and `c2D < k` (forces `u_D ≥ k + 6`). -/
lemma no_A_D_only12 (hc : c = 3 * n + b) (hs : s = n + b) (hb : b ≤ n)
    (hK : 2 * (2 + k) ≤ n) (width : ∀ X ∈ P, ∀ x ∈ X, x ≤ k)
    (h : BestP 2 c s P) (hA : A ∈ P) (hB : B ∈ P) {D : Bag} (hD : D ∈ P)
    (hAB : A ≠ B) (hAD : A ≠ D) (hBD : B ≠ D)
    (over : s + c < A.sum + weightP 2 A) (hDpos : s ≤ D.sum) (bad : B.sum < s)
    (huB : unitsP 2 c B ≤ 2) (hrich : 3 * D.count 1 < unitsP 2 c D)
    (hc2D_lt : D.count 2 < k) (hle2 : ∀ z ∈ D, z ≤ 2) : False := by
  have legA := h.ok A hA; have legB := h.ok B hB; have legD := h.ok D hD
  have hδu := over_avg_delta_ge_two hc hs legA over
  have hApos : s < A.sum := by omega
  have hAne : A ≠ 0 := by intro e; rw [e] at hApos; simp at hApos
  have ⟨hc1B, _⟩ := bad_small_units_ones hc hs hb legB bad huB
  have hBinfo : 3 ≤ B.count 1 ∨ (1 ≤ unitsP 2 c B ∧ 1 ≤ B.count 1) := by
    by_cases huB0 : unitsP 2 c B = 0
    · exact Or.inl (by have := (bad_zero_units hc hs hb legB bad huB0).2.2; omega)
    · exact Or.inr ⟨by omega, hc1B⟩
  have hD_sum12 : D.sum = D.count 1 + 2 * D.count 2 ∧ D.card = D.count 1 + D.count 2 := by
    have : ∀ X : Bag, Pos X → (∀ z ∈ X, z ≤ 2) →
        X.sum = X.count 1 + 2 * X.count 2 ∧ X.card = X.count 1 + X.count 2 := by
      intro X hX h2
      induction X using Multiset.induction_on with
      | empty => simp
      | cons a R ih =>
        obtain ⟨ha, hR⟩ := pos_cons.mp hX
        have := h2 a (by simp)
        have ⟨hS, hC⟩ := ih hR (fun y hy => h2 y (by simp [hy]))
        rw [Multiset.sum_cons, Multiset.card_cons, Multiset.count_cons, Multiset.count_cons]
        have : a = 1 ∨ a = 2 := by omega
        rcases this with rfl | rfl <;> simp <;> omega
    exact this D legD.pos hle2
  have hcapD := legD.cap
  have huD1 : 1 ≤ unitsP 2 c D := by omega
  obtain ⟨qD, hqD, hqD2⟩ := exists_ge2_of_rich_pos hc hs hb legD.pos hDpos hrich
  have hqD_eq2 : qD = 2 := by have := hle2 qD hqD; omega
  have h2mD : 2 ∈ D := hqD_eq2 ▸ hqD
  have hc2D_pos : 1 ≤ D.count 2 := Multiset.count_pos.mpr h2mD
  have hDeq_s : D.sum = s := by
    by_contra! hne
    have hDgt : s + 1 ≤ D.sum := by omega
    by_cases huB0 : unitsP 2 c B = 0
    · have hc2D2 : 2 ≤ D.count 2 := by
        unfold unitsP at hrich; unfold weightP at hcapD hrich; rw [hc, hs] at *; omega
      have hc1B4 : 4 ≤ B.count 1 := (bad_zero_units hc hs hb legB bad huB0).2.2
      obtain ⟨U2, eU2⟩ := extract_rep hc2D2
      exact no_donor_swap_two_pairBag h hD hB hDpos bad
        (q1 := 2) (q2 := 2) (a := 3) (d := 0) (U := U2)
        (by simpa [Multiset.replicate_succ] using eU2) (by omega) (Nat.zero_le _)
        (by omega) (by omega) (by omega) (by omega)
    · exact no_donor_direct hc hs hb hK h hD hB hDpos bad huB huD1 h2mD le_rfl (by omega)
        (Or.inr (by omega)) (Or.inr (Or.inr (by omega))) (by omega)
  have huD_big : k + 2 ≤ unitsP 2 c D := by
    unfold unitsP at hrich ⊢; unfold weightP at hcapD hrich ⊢; rw [hc, hs] at *; omega
  have hc2D2 : 2 ≤ D.count 2 := by
    unfold unitsP at huD_big; unfold weightP at hcapD huD_big; rw [hc, hs] at *; omega
  obtain ⟨x, hxA, hminA⟩ := exists_min_mem hAne
  have hx1 : 1 ≤ x := legA.pos x hxA
  have hxk : x ≤ k := width A hA x hxA
  by_cases hxe1 : x = 1
  · exact no_A_1_D2 h hA hB hD hAB hAD hBD (by omega) hDpos bad (hxe1 ▸ hxA) hc2D2 (by omega) hBinfo
  have hxδ : s + x ≤ A.sum := by
    by_cases hx3 : 3 ≤ x
    · exact over_avg_min_le_delta hc hs hb hK legA hδu hx3 hxk hminA
    · omega
  have hc1D_pos : 1 ≤ D.count 1 := by
    unfold unitsP at huD_big; unfold weightP at hcapD huD_big; rw [hc, hs] at *; omega
  obtain ⟨Z, eD⟩ := extract_from_erase h2mD (a0 := 1) (d0 := 0)
    (by rw [Multiset.count_erase_of_ne (by omega : 1 ≠ 2)]; omega) (Nat.zero_le _)
  rcases hBinfo with h1B3 | ⟨huB1, h1B1⟩
  · -- u_B = 0: A: -x, +1; B: -1^3, +2^2; D: +x, -2^2, +1^2 (needs 2 copies of 2 in D!).
    have h2er : 1 ≤ (D.erase 2).count 2 := by
      have := congrArg (Multiset.count 2) (Multiset.cons_erase h2mD).symm
      rw [Multiset.count_cons_self] at this; omega
    obtain ⟨Z2, eD2⟩ := extract_from_erase h2mD (a0 := 0) (d0 := 1) (Nat.zero_le _) h2er
    obtain ⟨U, eA⟩ := Multiset.exists_cons_of_mem hxA
    obtain ⟨V, eB⟩ := extract_rep h1B3
    have posA := legA.pos; rw [eA, pos_cons] at posA
    have posB := legB.pos; rw [eB, pos_add] at posB
    have posD := legD.pos; rw [eD2, pos_cons, pos_add] at posD
    have hrep1w (r : ℕ) : weightP 2 (Multiset.replicate r 1) = 3 * r := by
      simpa [pairBag] using pairBag_weight 2 r 0
    have hrep2w (r : ℕ) : weightP 2 (Multiset.replicate r 2) = 4 * r := by
      simpa [pairBag] using pairBag_weight 2 0 r
    have capA := legA.cap; rw [eA, weightP_cons] at capA
    have capB := legB.cap; rw [eB, weightP_add, hrep1w] at capB
    have capD' := legD.cap; rw [eD2, weightP_cons, weightP_add, pairBag_weight] at capD'
    unfold unitsP at huD_big; rw [eD2, weightP_cons, weightP_add, pairBag_weight] at huD_big
    refine three_row_subbag h hA hB hD hAB hAD hBD
      (A' := 1 ::ₘ U) (B' := Multiset.replicate 2 2 + V) (D' := x ::ₘ (Multiset.replicate 2 1 + Z2))
      ⟨pos_cons.mpr ⟨by omega, posA.2⟩, by rw [weightP_cons]; omega⟩
      ⟨pos_add.mpr ⟨by simpa [pairBag] using pairBag_pos 0 2, posB.2⟩, by rw [weightP_add, hrep2w]; omega⟩
      ⟨pos_cons.mpr ⟨posA.1, pos_add.mpr ⟨by simpa [pairBag] using pairBag_pos 2 0, posD.2.2⟩⟩,
        by rw [weightP_cons, weightP_add, hrep1w]; omega⟩
      (by rw [eA, eB, eD2]; simp [pairBag, Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; ac_rfl) ?_
    simp only [lossP]
    rw [eA, Multiset.sum_cons] at hxδ ⊢
    rw [eB, Multiset.sum_add] at bad ⊢
    rw [eD2, Multiset.sum_cons, Multiset.sum_add] at hDpos ⊢
    simp only [Multiset.sum_cons, Multiset.sum_add, pairBag_sum,
      Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id] at *
    omega
  · -- u_B ≥ 1: A: -x, +1; B: -1, +2; D: +x, -2.
    exact no_three_row_adb h hA hB hD hAB hAD hBD bad hxA eD h1B1 (Nat.zero_le _)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Shared algebraic lower bound for any rich row `X` with `X.count 2 ≤ 1` and `3 * δ_X ≤ 2 * q3 - 4`.
Proves `2 * q3 - 2 ≤ u_X` and `5 ≤ u_X`. -/
lemma rich_c2_le1_u_lb {X : Bag} {q3 : ℕ} (hc : c = 3 * n + b) (hs : s = n + b) (hb : b ≤ n)
    (hK : 2 * (2 + k) ≤ n) (legX : LegalP 2 c X) (hXpos : s ≤ X.sum)
    (hrich : 3 * X.count 1 < unitsP 2 c X) (hc2_1 : X.count 2 ≤ 1)
    (hq3_ge3 : 3 ≤ q3) (hq3k : q3 ≤ k)
    (hge3 : ∀ z ∈ X, 3 ≤ z → q3 ≤ z) (hδ_bound : 3 * (X.sum - s) ≤ 2 * q3 - 4) :
    2 * q3 - 2 ≤ unitsP 2 c X ∧ 5 ≤ unitsP 2 c X := by
  have hsum_lb := sum_lb_with_12 legX.pos hq3_ge3 hge3
  have hcapX := legX.cap
  let δ := X.sum - s
  have hXsum : X.sum = s + δ := by dsimp [δ]; omega
  have h2cardX : 2 * X.card = 2 * n - δ - unitsP 2 c X := by
    dsimp [δ]; unfold unitsP; unfold weightP at hcapX ⊢; rw [hc, hs] at *; omega
  have hsum_leX : X.sum ≤ 2 * n + δ := by rw [hXsum, hs]; omega
  have hmulX : q3 * (2 * n - δ - unitsP 2 c X) + 2 * X.count 1 + 4 * X.count 2 ≤
      2 * (2 * n + δ) + 2 * q3 * (X.count 1 + X.count 2) := by
    rw [← h2cardX]; nlinarith only [hsum_lb, hsum_leX]
  have hsub : δ + unitsP 2 c X ≤ 2 * n := by dsimp [δ]; unfold unitsP; unfold weightP at hcapX ⊢; rw [hc, hs] at *; omega
  have hsub2 : unitsP 2 c X ≤ 2 * n - δ := by omega
  have hsub1 : δ ≤ 2 * n := by omega
  have hz_base : (q3 : ℤ) * (2 * n - δ - unitsP 2 c X) ≤
      2 * (2 * n + δ) + 2 * (q3 - 1) * X.count 1 + 2 * (q3 - 2) * X.count 2 := by
    have hz : ((q3 * (2 * n - δ - unitsP 2 c X) + 2 * X.count 1 + 4 * X.count 2 : ℕ) : ℤ) ≤
        ((2 * (2 * n + δ) + 2 * q3 * (X.count 1 + X.count 2) : ℕ) : ℤ) := by exact_mod_cast hmulX
    push_cast [hsub2, hsub1] at hz; linarith
  have h3c1 : (3 * (X.count 1 : ℤ) + 1) ≤ (unitsP 2 c X : ℤ) := by
    have : 3 * X.count 1 + 1 ≤ unitsP 2 c X := by omega
    exact_mod_cast this
  have hc2z : (X.count 2 : ℤ) ≤ 1 := by exact_mod_cast hc2_1
  have hq3z : (3 : ℤ) ≤ q3 := by exact_mod_cast hq3_ge3
  have hq3kz : (q3 : ℤ) ≤ k := by exact_mod_cast hq3k
  have hnz : (2 * k + 4 : ℤ) ≤ n := by exact_mod_cast (by omega : 2 * k + 4 ≤ n)
  have hδz : (3 * (δ : ℤ)) ≤ 2 * q3 - 4 := by
    have : 3 * δ + 4 ≤ 2 * q3 := by dsimp [δ]; omega
    have hz : ((3 * δ + 4 : ℕ) : ℤ) ≤ ((2 * q3 : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at hz; linarith
  have hmain : 6 * ((q3 : ℤ) - 2) * n + 2 * (q3 - 1) ≤
      (5 * q3 - 2) * unitsP 2 c X + 3 * (q3 + 2) * δ + 6 * (q3 - 2) * X.count 2 := by
    nlinarith only [hz_base, h3c1, hq3z]
  have hδmul : 3 * ((q3 : ℤ) + 2) * δ ≤ ((q3 : ℤ) + 2) * (2 * q3 - 4) := by
    have hqpos : (0 : ℤ) ≤ (q3 : ℤ) + 2 := by omega
    nlinarith only [hδz, hqpos]
  have h5 : (5 : ℤ) ≤ unitsP 2 c X := by
    by_cases h3 : q3 = 3
    · have hq3e : (q3 : ℤ) = 3 := by exact_mod_cast h3
      have hδ0 : (δ : ℤ) = 0 := by
        have : δ = 0 := by dsimp [δ]; omega
        exact_mod_cast this
      nlinarith only [hmain, hq3e, hδ0, hc2z, hq3kz, hnz]
    · have hq4 : (4 : ℤ) ≤ q3 := by exact_mod_cast (by omega : 4 ≤ q3)
      nlinarith only [hmain, hδmul, hc2z, hq4, hq3kz, hnz]
  have h2q : (2 * (q3 : ℤ) - 2) ≤ unitsP 2 c X := by
    by_cases h3 : q3 = 3
    · have : (q3 : ℤ) = 3 := by exact_mod_cast h3
      linarith
    · have hq4 : (4 : ℤ) ≤ q3 := by exact_mod_cast (by omega : 4 ≤ q3)
      nlinarith only [hmain, hδz, hc2z, hq4, hq3kz, hnz]
  have h2q_nat : 2 * q3 - 2 ≤ unitsP 2 c X := by
    have : ((2 * q3 - 2 : ℕ) : ℤ) ≤ (unitsP 2 c X : ℤ) := by omega
    exact_mod_cast this
  exact ⟨h2q_nat, by exact_mod_cast h5⟩

/-- Close the single corner case `u_B = 0, u_D = 1, c1D = 0, c2D ≤ 1, q3 % 3 = 2, s + q3 ≤ D.sum + t`. -/
lemma no_donor_uB0_uD1_mod2 (hc : c = 3 * n + b) (hs : s = n + b) (hb : b ≤ n)
    (hK : 2 * (2 + k) ≤ n) (width : ∀ X ∈ P, ∀ x ∈ X, x ≤ k)
    (h : BestP 2 c s P) {D : Bag} (hD : D ∈ P) (hB : B ∈ P)
    (hDpos : s ≤ D.sum) (bad : B.sum < s)
    (huB0 : unitsP 2 c B = 0) (huD1 : unitsP 2 c D = 1)
    (hc1D0 : D.count 1 = 0) (hc2D_1 : D.count 2 ≤ 1)
    {q3 : ℕ} (hq3D : q3 ∈ D) (hq3_ge3 : 3 ≤ q3) (hq3k : q3 ≤ k)
    (hq3m : q3 % 3 = 2) (hge3 : ∀ z ∈ D, 3 ≤ z → q3 ≤ z)
    (hkeep3 : s + q3 ≤ D.sum + (q3 + 2 - unitsP 2 c B + 2) / 3) : False := by
  have legD := h.ok D hD; have legB := h.ok B hB
  have hc1B4 : 4 ≤ B.count 1 := (bad_zero_units hc hs hb legB bad huB0).2.2
  have ⟨_, h12b⟩ := bad_small_units_12 hc hs hb hK legB bad (by omega)
  have hq3_5 : 5 ≤ q3 := by omega
  let t := (q3 + 4) / 3
  have ht_spec : 3 * t = q3 + 4 ∧ 3 ≤ t ∧ t < q3 := by dsimp [t]; omega
  by_cases hfit_pair : 1 ≤ B.count 2 ∧ t - 2 ≤ B.count 1
  · exact no_donor_swap_pairBag h hD hB hDpos bad hq3D hfit_pair.2 hfit_pair.1
      (by omega) (by rw [huB0] at hkeep3; dsimp [t] at hkeep3 ⊢; omega) (by omega) (by omega)
  by_cases hc2B_pos : 1 ≤ B.count 2
  · have ht_gt : B.count 1 < t - 2 := by omega
    obtain ⟨a, d, ha3, hwt⟩ := rep_34 (q3 + 2) (by omega)
    have hd_pos : 1 ≤ d := by omega
    have htle : t ≤ a + 2 * d := by omega
    have hd_le : d ≤ B.count 2 := by dsimp [t] at ht_gt; omega
    exact no_donor_swap_pairBag h hD hB hDpos bad (a := a) (d := d) hq3D (by omega) hd_le
      (by omega) (by rw [huB0] at hkeep3; dsimp [t] at hkeep3 htle ⊢; omega) (by omega) (by omega)
  · have hc2B0 : B.count 2 = 0 := by omega
    have hc1B_big : k + 3 ≤ B.count 1 := by omega
    -- Show 3 * (D.sum - s) ≥ 4 * k using sum_lb_with_12!
    let δ := D.sum - s
    have hDsum : D.sum = s + δ := by dsimp [δ]; omega
    have hcapD := legD.cap
    have h2cardD : 2 * D.card = 2 * n - δ - 1 := by
      dsimp [δ]; unfold unitsP at huD1; unfold weightP at hcapD huD1; rw [hc, hs] at *; omega
    have hsum_lb := sum_lb_with_12 legD.pos hq3_ge3 hge3
    have hsum_leD : D.sum ≤ 2 * n + δ := by rw [hDsum, hs]; omega
    have hmulD : q3 * (2 * n - δ - 1) + 4 * D.count 2 ≤ 2 * (2 * n + δ) + 2 * q3 * D.count 2 := by
      rw [hc1D0] at hsum_lb; rw [← h2cardD]; nlinarith only [hsum_lb, hsum_leD]
    have hsub : δ + 1 ≤ 2 * n := by dsimp [δ]; unfold unitsP at huD1; unfold weightP at hcapD huD1; rw [hc, hs] at *; omega
    have hz : ((q3 * (2 * n - δ - 1) + 4 * D.count 2 : ℕ) : ℤ) ≤
        ((2 * (2 * n + δ) + 2 * q3 * D.count 2 : ℕ) : ℤ) := by exact_mod_cast hmulD
    have hsub2 : 1 ≤ 2 * n - δ := by omega
    have hsub1 : δ ≤ 2 * n := by omega
    push_cast [hsub2, hsub1] at hz
    have hq3z : (5 : ℤ) ≤ q3 := by exact_mod_cast hq3_5
    have hq3kz : (q3 : ℤ) ≤ k := by exact_mod_cast hq3k
    have hnz : (2 * k + 4 : ℤ) ≤ n := by exact_mod_cast (by omega : 2 * k + 4 ≤ n)
    have hc2z : (D.count 2 : ℤ) ≤ 1 := by exact_mod_cast hc2D_1
    have h4k_δ : 4 * k ≤ 3 * δ := by
      have : (4 * k : ℤ) ≤ 3 * δ := by nlinarith only [hz, hq3z, hq3kz, hnz, hc2z]
      exact_mod_cast this
    -- Since D.sum = s + δ ≥ 2k + 5 + 4k/3 and D.count 1 = 0, D.count 2 ≤ 1, D.erase q3 has some q' ≥ 3!
    have hq'_ex : ∃ q' ∈ D.erase q3, 3 ≤ q' := by
      by_contra! hle2
      have hWsum : (D.erase q3).sum ≤ 2 * (D.erase q3).count 2 := by
        have h1W : (D.erase q3).count 1 = 0 := by
          rw [Multiset.count_erase_of_ne (by omega : 1 ≠ q3)]; exact hc1D0
        have hposW : Pos (D.erase q3) := fun z hz => legD.pos z (Multiset.mem_of_mem_erase hz)
        have : ∀ W : Bag, Pos W → W.count 1 = 0 → (∀ z ∈ W, z < 3) → W.sum ≤ 2 * W.count 2 := by
          intro W hWp hW1 hW3
          induction W using Multiset.induction_on with
          | empty => simp
          | cons a R ih =>
            obtain ⟨ha, hR⟩ := pos_cons.mp hWp
            have ha3 := hW3 a (by simp)
            have ha1 : a ≠ 1 := by
              intro e; subst e; rw [Multiset.count_cons_self] at hW1; omega
            have ha2 : a = 2 := by omega
            subst ha2
            have hR1 : R.count 1 = 0 := by rw [Multiset.count_cons] at hW1; simp at hW1; exact Multiset.count_eq_zero.mpr hW1
            have := ih hR hR1 (fun z hz => hW3 z (by simp [hz]))
            rw [Multiset.sum_cons, Multiset.count_cons_self]; omega
        exact this (D.erase q3) hposW h1W hle2
      have h2W : (D.erase q3).count 2 ≤ 1 := by
        rw [Multiset.count_erase_of_ne (by omega : 2 ≠ q3)]; exact hc2D_1
      have hcons : q3 + (D.erase q3).sum = D.sum := by
        have := congrArg Multiset.sum (Multiset.cons_erase hq3D); simpa using this
      rw [hDsum, hs] at hcons; omega
    obtain ⟨q', hq'er, hq'3⟩ := hq'_ex
    have hq'D : q' ∈ D := Multiset.mem_of_mem_erase hq'er
    have hq'k : q' ≤ k := width D hD q' hq'D
    by_cases hq'm : q' % 3 ≠ 2
    · exact no_donor_direct hc hs hb hK h hD hB hDpos bad (by omega) (by omega) hq'D (by omega) hq'k
        (Or.inl hq'3) (Or.inl hq'm) (by omega)
    · have hq'2 : q' % 3 = 2 := by omega
      obtain ⟨U', eU'⟩ := Multiset.exists_cons_of_mem hq'er
      have eD : D = q3 ::ₘ q' ::ₘ U' := by rw [← Multiset.cons_erase hq3D, eU']
      let t' := (q3 + q' + 5) / 3
      exact no_donor_swap_two_pairBag h hD hB hDpos bad (q1 := q3) (q2 := q') (a := t') (d := 0) eD
        (by dsimp [t']; omega) (Nat.zero_le _) (by dsimp [t']; omega) (by dsimp [t']; omega)
        (by dsimp [t']; omega) (by dsimp [t']; omega)

/-- Helper: kill `u_B = 2, q3 % 3 = 0, D.sum - s = 2 * (q3 / 3) - 1` directly by `no_donor_swap_pairBag`. -/
lemma no_donor_uB2_mod0 (hc : c = 3 * n + b) (hs : s = n + b) (hb : b ≤ n)
    (hK : 2 * (2 + k) ≤ n) (h : BestP 2 c s P) {D : Bag} (hD : D ∈ P) (hB : B ∈ P)
    (hDpos : s ≤ D.sum) (bad : B.sum < s) (huB2 : unitsP 2 c B = 2)
    (huD1 : 1 ≤ unitsP 2 c D) {q3 : ℕ} (hq3D : q3 ∈ D) (hq3_ge3 : 3 ≤ q3) (hq3k : q3 ≤ k)
    (h3d : 3 * (D.sum - s) = 2 * q3 - 3) : False := by
  have legB := h.ok B hB
  have ⟨hc1B, _⟩ := bad_small_units_ones hc hs hb legB bad (by omega)
  have h12_big : 2 * k + 5 ≤ 2 * B.count 1 + B.count 2 := by
    have hcardB : n ≤ B.card := by
      have hcapB := legB.cap; unfold unitsP at huB2; unfold weightP at hcapB huB2; rw [hc, hs] at *; omega
    have h3B : 3 * B.card ≤ B.sum + 2 * B.count 1 + B.count 2 := by
      have aux : ∀ X : Bag, Pos X → 3 * X.card ≤ X.sum + 2 * X.count 1 + X.count 2 := by
        intro X hX
        induction X using Multiset.induction_on with
        | empty => simp
        | cons x R ih =>
          obtain ⟨hx, hR⟩ := pos_cons.mp hX
          have hih := ih hR
          rw [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons, Multiset.count_cons]
          by_cases h1 : x = 1
          · subst h1; simp; omega
          · by_cases h2 : x = 2
            · subst h2; simp; omega
            · simp [Ne.symm h1, Ne.symm h2]; omega
      exact aux B legB.pos
    rw [hs] at bad; omega
  let t := q3 / 3
  have hq3e : q3 = 3 * t := by dsimp [t]; omega
  have ht1 : 1 ≤ t := by omega
  by_cases h1_big : t + 1 ≤ B.count 1
  · exact no_donor_swap_pairBag h hD hB hDpos bad hq3D h1_big (Nat.zero_le _)
      (by omega) (by omega) (by omega) (by omega)
  · by_cases h2_big : 1 ≤ B.count 2 ∧ t - 1 ≤ B.count 1
    · exact no_donor_swap_pairBag h hD hB hDpos bad hq3D h2_big.2 h2_big.1
        (by omega) (by omega) (by omega) (by omega)
    · have hc2_pos : 1 ≤ B.count 2 := by omega
      have hc1_lt : B.count 1 < t - 1 := by omega
      let a := B.count 1
      let d := (3 * t - 3 * a + 3) / 4
      exact no_donor_swap_pairBag h hD hB hDpos bad hq3D (a := a) (d := d)
        le_rfl (by dsimp [a, d]; omega)
        (by dsimp [a, d]; omega) (by dsimp [a, d]; omega)
        (by dsimp [a, d]; omega) (by dsimp [a, d]; omega)

set_option maxHeartbeats 800000 in
/-- Helper for `no_A_D_q3` when `D.count 1 = 0`. -/
lemma no_A_D_q3_c1_zero (hc : c = 3 * n + b) (hs : s = n + b) (hb : b ≤ n)
    (hK : 2 * (2 + k) ≤ n) (width : ∀ X ∈ P, ∀ x ∈ X, x ≤ k)
    (h : BestP 2 c s P) (hA : A ∈ P) (hB : B ∈ P) {D : Bag} (hD : D ∈ P)
    (hAB : A ≠ B) (hAD : A ≠ D) (hBD : B ≠ D)
    (over : s + c < A.sum + weightP 2 A) (hDpos : s ≤ D.sum) (bad : B.sum < s)
    (huB : unitsP 2 c B ≤ 2) (hc1B : 1 ≤ B.count 1)
    (h12b : k - 1 ≤ B.count 1 + 2 * B.count 2)
    (hzeroB : unitsP 2 c B = 0 → 4 ≤ B.count 1)
    (hc1D0 : D.count 1 = 0) (hc2D_lt : D.count 2 < k)
    (hdD_not_c2 : ¬ (s + 1 ≤ D.sum ∧ 2 ≤ D.count 2))
    (hqA_fit : ∀ q ∈ A, 4 ≤ q → D.count 2 + 1 < q)
    (hno_2_c2 : ¬ (2 ∈ A ∧ 2 ≤ D.count 2))
    (hno_3_c2 : ¬ (3 ∈ A ∧ 2 ≤ D.count 2))
    (hno_1_c2 : ¬ (1 ∈ A ∧ 2 ≤ D.count 2 ∧ 4 ≤ unitsP 2 c D))
    {q3 : ℕ} (hq3D : q3 ∈ D) (hq3_ge3 : 3 ≤ q3) (hq3k : q3 ≤ k)
    (hge3 : ∀ z ∈ D, 3 ≤ z → q3 ≤ z) (hδ_bound : 3 * (D.sum - s) ≤ 2 * q3 - 4) : False := by
  have legA := h.ok A hA; have legD := h.ok D hD
  have hδu := over_avg_delta_ge_two hc hs legA over
  have hApos : s < A.sum := by omega
  have hAne : A ≠ 0 := by intro e; rw [e] at hApos; simp at hApos
  have hcapD := legD.cap
  let δ := D.sum - s
  have hDsum : D.sum = s + δ := by dsimp [δ]; omega
  have hsum_lb := sum_lb_with_12 legD.pos hq3_ge3 hge3
  have h2cardD : 2 * D.card = 2 * n - δ - unitsP 2 c D := by
    dsimp [δ]; unfold unitsP; unfold weightP at hcapD ⊢; rw [hc, hs] at *; omega
  have hsum_leD : D.sum ≤ 2 * n + δ := by rw [hDsum, hs]; omega
  have hmulD : q3 * (2 * n - δ - unitsP 2 c D) + 4 * D.count 2 ≤
      2 * (2 * n + δ) + 2 * q3 * D.count 2 := by
    rw [hc1D0] at hsum_lb; rw [← h2cardD]; nlinarith only [hsum_lb, hsum_leD]
  have hsub : δ + unitsP 2 c D ≤ 2 * n := by dsimp [δ]; unfold unitsP; unfold weightP at hcapD ⊢; rw [hc, hs] at *; omega
  have hsub2 : unitsP 2 c D ≤ 2 * n - δ := by omega
  have hsub1 : δ ≤ 2 * n := by omega
  have hz_base : (q3 : ℤ) * (2 * n - δ - unitsP 2 c D) ≤
      2 * (2 * n + δ) + 2 * (q3 - 2) * D.count 2 := by
    have hz : ((q3 * (2 * n - δ - unitsP 2 c D) + 4 * D.count 2 : ℕ) : ℤ) ≤
        ((2 * (2 * n + δ) + 2 * q3 * D.count 2 : ℕ) : ℤ) := by exact_mod_cast hmulD
    push_cast [hsub2, hsub1] at hz; linarith
  have hq3z : (3 : ℤ) ≤ q3 := by exact_mod_cast hq3_ge3
  have hq3kz : (q3 : ℤ) ≤ k := by exact_mod_cast hq3k
  have hnz : (2 * k + 4 : ℤ) ≤ n := by exact_mod_cast (by omega : 2 * k + 4 ≤ n)
  have hc2kz : (D.count 2 : ℤ) ≤ k - 1 := by
    have : D.count 2 + 1 ≤ k := by omega
    have hz : ((D.count 2 + 1 : ℕ) : ℤ) ≤ k := by exact_mod_cast this
    push_cast at hz; linarith
  have hδz : (3 * (δ : ℤ)) ≤ 2 * q3 - 4 := by
    have : 3 * δ + 4 ≤ 2 * q3 := by dsimp [δ]; omega
    have hz : ((3 * δ + 4 : ℕ) : ℤ) ≤ ((2 * q3 : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at hz; linarith
  have huD_2q : 2 * q3 - 1 ≤ unitsP 2 c D := by
    by_cases hc2_2 : 2 ≤ D.count 2
    · have hδ0 : (δ : ℤ) = 0 := by
        have : δ = 0 := by dsimp [δ]; omega
        exact_mod_cast this
      have : (2 * (q3 : ℤ) - 1) ≤ unitsP 2 c D := by
        nlinarith only [hz_base, hq3z, hq3kz, hnz, hc2kz, hδ0]
      have : ((2 * q3 - 1 : ℕ) : ℤ) ≤ unitsP 2 c D := by omega
      exact_mod_cast this
    · have hc2_1 : (D.count 2 : ℤ) ≤ 1 := by exact_mod_cast (by omega : D.count 2 ≤ 1)
      have : (2 * (q3 : ℤ) - 1) ≤ unitsP 2 c D := by
        nlinarith only [hz_base, hq3z, hq3kz, hnz, hc2_1, hδz]
      have : ((2 * q3 - 1 : ℕ) : ℤ) ≤ unitsP 2 c D := by omega
      exact_mod_cast this
  have huD_6 : 6 ≤ unitsP 2 c D := by
    by_cases hq4 : 4 ≤ q3
    · omega
    · have hq3e : (q3 : ℤ) = 3 := by exact_mod_cast (by omega : q3 = 3)
      have hδ0 : (δ : ℤ) = 0 := by
        have : δ = 0 := by dsimp [δ]; omega
        exact_mod_cast this
      have : (6 : ℤ) ≤ unitsP 2 c D := by
        nlinarith only [hz_base, hq3e, hq3kz, hnz, hc2kz, hδ0]
      exact_mod_cast this
  obtain ⟨x, hxA, hminA⟩ := exists_min_mem hAne
  have hx1 : 1 ≤ x := legA.pos x hxA
  have hxk : x ≤ k := width A hA x hxA
  by_cases hxe1 : x = 1
  · have hc2_1 : D.count 2 ≤ 1 := by
      by_contra! hge2; exact hno_1_c2 ⟨hxe1 ▸ hxA, hge2, by omega⟩
    obtain ⟨ap, dp, hapB, hdpB, hge_ap, hlt_ap, hfitB_ap, hwt_ap⟩ :=
      exists_pairBag_range huB hc1B (by omega : q3 - 1 ≤ B.count 1 + 2 * B.count 2) hzeroB hq3_ge3 (by omega : q3 - 1 < q3)
    exact no_three_row_adb h hA hB hD hAB hAD hBD bad hxA
      (a0 := 0) (d0 := 0) (Z := D.erase q3) (by rw [pairBag]; simp [Multiset.cons_erase hq3D])
      hapB hdpB (by omega) (by omega) (by omega) hlt_ap hfitB_ap (by omega) (by omega)
  have hx2 : 2 ≤ x := by omega
  have hxδ : s + x ≤ A.sum := by
    by_cases hx3 : 3 ≤ x
    · exact over_avg_min_le_delta hc hs hb hK legA hδu hx3 hxk hminA
    · omega
  let r := min (D.count 2) (min ((x + 2) / 4) ((x - 1) / 2))
  have h2er : r ≤ (D.erase q3).count 2 := by
    rw [Multiset.count_erase_of_ne (by omega : 2 ≠ q3)]; dsimp [r]; omega
  obtain ⟨Z, eD⟩ := extract_from_erase hq3D (a0 := 0) (d0 := r) (Nat.zero_le _) h2er
  have hineq1 : x + 4 ≤ 4 * r + unitsP 2 c D := by
    by_cases hc2_2 : 2 ≤ D.count 2
    · have hx4 : 4 ≤ x := by
        by_contra! hlt4
        rcases (show x = 2 ∨ x = 3 by omega) with rfl | rfl
        · exact hno_2_c2 ⟨hxA, hc2_2⟩
        · exact hno_3_c2 ⟨hxA, hc2_2⟩
      have hxc2 : D.count 2 + 2 ≤ x := by have := hqA_fit x hxA hx4; omega
      have hδ0 : (δ : ℤ) = 0 := by
        have : δ = 0 := by dsimp [δ]; omega
        exact_mod_cast this
      have hc2_x : (D.count 2 : ℤ) ≤ (x : ℤ) - 2 := by
        have : ((D.count 2 + 2 : ℕ) : ℤ) ≤ x := by exact_mod_cast hxc2
        push_cast at this; linarith
      have hxz : (x : ℤ) ≤ k := by exact_mod_cast hxk
      have h4r_ge : x ≤ 4 * r + 1 ∨ r = D.count 2 := by dsimp [r]; omega
      rcases h4r_ge with hbig | hrc
      · omega
      · have : (x : ℤ) + 4 ≤ 4 * D.count 2 + unitsP 2 c D := by
          nlinarith only [hz_base, hq3z, hq3kz, hnz, hδ0, hc2_x, hxz]
        have : x + 4 ≤ 4 * D.count 2 + unitsP 2 c D := by exact_mod_cast this
        omega
    · have hc2_1 : (D.count 2 : ℤ) ≤ 1 := by exact_mod_cast (by omega : D.count 2 ≤ 1)
      have hxz : (x : ℤ) ≤ k := by exact_mod_cast hxk
      by_cases hq4 : 4 ≤ q3
      · have hq4z : (4 : ℤ) ≤ q3 := by exact_mod_cast hq4
        have : (x : ℤ) + 4 ≤ unitsP 2 c D := by
          nlinarith only [hz_base, hq4z, hq3kz, hnz, hc2_1, hδz, hxz]
        have : x + 4 ≤ unitsP 2 c D := by exact_mod_cast this
        omega
      · have hq3e : (q3 : ℤ) = 3 := by exact_mod_cast (by omega : q3 = 3)
        have hδ0 : (δ : ℤ) = 0 := by
          have : δ = 0 := by dsimp [δ]; omega
          exact_mod_cast this
        have hlb : 4 * k + 8 - 2 * D.count 2 ≤ 3 * unitsP 2 c D := by
          have : (4 * k + 8 - 2 * (D.count 2 : ℤ)) ≤ 3 * unitsP 2 c D := by
            nlinarith only [hz_base, hq3e, hq3kz, hnz, hδ0]
          have : ((4 * k + 8 - 2 * D.count 2 : ℕ) : ℤ) ≤ ((3 * unitsP 2 c D : ℕ) : ℤ) := by omega
          exact_mod_cast this
        have hr_info : (1 ≤ D.count 2 ∧ 3 ≤ x → 1 ≤ r) := by intro ⟨h1, h3⟩; dsimp [r]; omega
        by_cases hcd : 1 ≤ D.count 2 ∧ 3 ≤ x
        · have := hr_info hcd; omega
        · omega
  have hineq2 : 2 * q3 + 2 * r ≤ 2 * x + unitsP 2 c D := by dsimp [r]; omega
  let needS := max (q3 + 2 * r - x) ((q3 + 2 - unitsP 2 c B + 2) / 3)
  have hneed_lt : needS < q3 := by dsimp [needS, r]; omega
  obtain ⟨ap, dp, hapB, hdpB, hge_ap, hlt_ap, hfitB_ap, hwt_ap⟩ :=
    exists_pairBag_range huB hc1B (by omega : q3 - 1 ≤ B.count 1 + 2 * B.count 2) hzeroB hq3_ge3 hneed_lt
  have hwt_bound : 3 * ap + 4 * dp ≤ max (q3 + 4) (3 * (q3 + 2 * r - x)) := by
    refine le_trans hwt_ap ?_
    dsimp [needS]; omega
  exact no_three_row_adb h hA hB hD hAB hAD hBD bad hxA eD hapB hdpB
    (by dsimp [r]; omega) (by dsimp [r]; omega) (by dsimp [r]; omega)
    hlt_ap hfitB_ap (by omega) (by omega)

set_option maxHeartbeats 800000 in
/-- Helper for `no_A_D_q3` when `1 ≤ D.count 1`. -/
lemma no_A_D_q3_c1_pos (hc : c = 3 * n + b) (hs : s = n + b) (hb : b ≤ n)
    (hK : 2 * (2 + k) ≤ n) (width : ∀ X ∈ P, ∀ x ∈ X, x ≤ k)
    (h : BestP 2 c s P) (hA : A ∈ P) (hB : B ∈ P) {D : Bag} (hD : D ∈ P)
    (hAB : A ≠ B) (hAD : A ≠ D) (hBD : B ≠ D)
    (over : s + c < A.sum + weightP 2 A) (hDpos : s ≤ D.sum) (bad : B.sum < s)
    (huB : unitsP 2 c B ≤ 2) (hc1B : 1 ≤ B.count 1)
    (h12b : k - 1 ≤ B.count 1 + 2 * B.count 2)
    (hzeroB : unitsP 2 c B = 0 → 4 ≤ B.count 1)
    (hrich : 3 * D.count 1 < unitsP 2 c D) (hc1D1 : 1 ≤ D.count 1) (hc2D_lt : D.count 2 < k)
    (hdD_not_c2 : ¬ (s + 1 ≤ D.sum ∧ 2 ≤ D.count 2))
    (hqA_fit : ∀ q ∈ A, 4 ≤ q → D.count 2 + 1 < q)
    (hno_2_c2 : ¬ (2 ∈ A ∧ 2 ≤ D.count 2))
    (hno_3_c2 : ¬ (3 ∈ A ∧ 2 ≤ D.count 2))
    (hno_1_c2 : ¬ (1 ∈ A ∧ 2 ≤ D.count 2 ∧ 4 ≤ unitsP 2 c D))
    {q3 : ℕ} (hq3D : q3 ∈ D) (hq3_ge3 : 3 ≤ q3) (hq3k : q3 ≤ k)
    (hge3 : ∀ z ∈ D, 3 ≤ z → q3 ≤ z) (hδ_bound : 3 * (D.sum - s) ≤ 2 * q3 - 4) : False := by
  have legA := h.ok A hA; have legD := h.ok D hD
  have hδu := over_avg_delta_ge_two hc hs legA over
  have hApos : s < A.sum := by omega
  have hAne : A ≠ 0 := by intro e; rw [e] at hApos; simp at hApos
  have huD4 : 4 ≤ unitsP 2 c D := by omega
  have hcapD := legD.cap
  let δ := D.sum - s
  have hDsum : D.sum = s + δ := by dsimp [δ]; omega
  have hsum_lb := sum_lb_with_12 legD.pos hq3_ge3 hge3
  have h2cardD : 2 * D.card = 2 * n - δ - unitsP 2 c D := by
    dsimp [δ]; unfold unitsP; unfold weightP at hcapD ⊢; rw [hc, hs] at *; omega
  have hsum_leD : D.sum ≤ 2 * n + δ := by rw [hDsum, hs]; omega
  have hmulD : q3 * (2 * n - δ - unitsP 2 c D) + 2 * D.count 1 + 4 * D.count 2 ≤
      2 * (2 * n + δ) + 2 * q3 * (D.count 1 + D.count 2) := by
    rw [← h2cardD]; nlinarith only [hsum_lb, hsum_leD]
  have hsub : δ + unitsP 2 c D ≤ 2 * n := by dsimp [δ]; unfold unitsP; unfold weightP at hcapD ⊢; rw [hc, hs] at *; omega
  have hsub2 : unitsP 2 c D ≤ 2 * n - δ := by omega
  have hsub1 : δ ≤ 2 * n := by omega
  have hz_base : (q3 : ℤ) * (2 * n - δ - unitsP 2 c D) ≤
      2 * (2 * n + δ) + 2 * (q3 - 1) * D.count 1 + 2 * (q3 - 2) * D.count 2 := by
    have hz : ((q3 * (2 * n - δ - unitsP 2 c D) + 2 * D.count 1 + 4 * D.count 2 : ℕ) : ℤ) ≤
        ((2 * (2 * n + δ) + 2 * q3 * (D.count 1 + D.count 2) : ℕ) : ℤ) := by exact_mod_cast hmulD
    push_cast [hsub2, hsub1] at hz; linarith
  have h3c1 : (3 * (D.count 1 : ℤ) + 1) ≤ (unitsP 2 c D : ℤ) := by
    have : 3 * D.count 1 + 1 ≤ unitsP 2 c D := by omega
    exact_mod_cast this
  have hq3z : (3 : ℤ) ≤ q3 := by exact_mod_cast hq3_ge3
  have hq3kz : (q3 : ℤ) ≤ k := by exact_mod_cast hq3k
  have hnz : (2 * k + 4 : ℤ) ≤ n := by exact_mod_cast (by omega : 2 * k + 4 ≤ n)
  have hc2kz : (D.count 2 : ℤ) ≤ (k : ℤ) - 1 := by
    have : ((D.count 2 + 1 : ℕ) : ℤ) ≤ k := by exact_mod_cast (by omega : D.count 2 + 1 ≤ k)
    push_cast at this; linarith
  have hδz : (3 * (δ : ℤ)) ≤ 2 * q3 - 4 := by
    have : 3 * δ + 4 ≤ 2 * q3 := by dsimp [δ]; omega
    have hz : ((3 * δ + 4 : ℕ) : ℤ) ≤ ((2 * q3 : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at hz; linarith
  obtain ⟨x, hxA, hminA⟩ := exists_min_mem hAne
  have hx1 : 1 ≤ x := legA.pos x hxA
  have hxk : x ≤ k := width A hA x hxA
  by_cases hxe1 : x = 1
  · have hc2_1 : D.count 2 ≤ 1 := by
      by_contra! hge2; exact hno_1_c2 ⟨hxe1 ▸ hxA, hge2, huD4⟩
    obtain ⟨huD_2q, huD_5⟩ := rich_c2_le1_u_lb hc hs hb hK legD hDpos hrich hc2_1 hq3_ge3 hq3k hge3 hδ_bound
    obtain ⟨ap, dp, hapB, hdpB, hge_ap, hlt_ap, hfitB_ap, hwt_ap⟩ :=
      exists_pairBag_range huB hc1B (by omega : q3 - 1 ≤ B.count 1 + 2 * B.count 2) hzeroB hq3_ge3 (by omega : q3 - 1 < q3)
    exact no_three_row_adb h hA hB hD hAB hAD hBD bad hxA
      (a0 := 0) (d0 := 0) (Z := D.erase q3) (by rw [pairBag]; simp [Multiset.cons_erase hq3D])
      hapB hdpB (by omega) (by omega) (by omega) hlt_ap hfitB_ap (by omega) (by omega)
  have hx2 : 2 ≤ x := by omega
  have hxδ : s + x ≤ A.sum := by
    by_cases hx3 : 3 ≤ x
    · exact over_avg_min_le_delta hc hs hb hK legA hδu hx3 hxk hminA
    · omega
  let a0 := min (D.count 1) (min ((x + 2) / 3) (x - 1))
  let r := min (D.count 2) (min ((x + 2 - 3 * a0) / 4) ((x - 1 - a0) / 2))
  have h1er : a0 ≤ (D.erase q3).count 1 := by
    rw [Multiset.count_erase_of_ne (by omega : 1 ≠ q3)]; dsimp [a0]; omega
  have h2er : r ≤ (D.erase q3).count 2 := by
    rw [Multiset.count_erase_of_ne (by omega : 2 ≠ q3)]; dsimp [r]; omega
  obtain ⟨Z, eD⟩ := extract_from_erase hq3D h1er h2er
  have hineqs : x + 4 ≤ 3 * a0 + 4 * r + unitsP 2 c D ∧ 2 * q3 + 2 * r ≤ 2 * x + unitsP 2 c D := by
    by_cases ha_eq : a0 = D.count 1
    · have hc1z : (D.count 1 : ℤ) = a0 := by exact_mod_cast ha_eq.symm
      have ha_le : a0 ≤ x - 1 := by dsimp [a0]; omega
      have hr_le : a0 + 2 * r ≤ x - 1 := by dsimp [r]; omega
      have hxz : (x : ℤ) ≤ k := by exact_mod_cast hxk
      by_cases hc2_2 : 2 ≤ D.count 2
      · have hx4 : 4 ≤ x := by
          by_contra! hlt4
          rcases (show x = 2 ∨ x = 3 by omega) with rfl | rfl
          · exact hno_2_c2 ⟨hxA, hc2_2⟩
          · exact hno_3_c2 ⟨hxA, hc2_2⟩
        have hδ0 : (δ : ℤ) = 0 := by
          have : δ = 0 := by dsimp [δ]; omega
          exact_mod_cast this
        have h2q_sum : 2 * q3 - 1 ≤ unitsP 2 c D + 2 * a0 := by
          have : (2 * (q3 : ℤ) - 1) ≤ unitsP 2 c D + 2 * a0 := by
            nlinarith only [hz_base, hq3z, hq3kz, hnz, hc2kz, hδ0, hc1z]
          have : ((2 * q3 - 1 : ℕ) : ℤ) ≤ ((unitsP 2 c D + 2 * a0 : ℕ) : ℤ) := by omega
          exact_mod_cast this
        have hx_sum : x + 4 ≤ unitsP 2 c D + 3 * a0 + 4 * r := by
          by_cases hq4 : 4 ≤ q3
          · have hq4z : (4 : ℤ) ≤ q3 := by exact_mod_cast hq4
            have : (x : ℤ) + 4 ≤ unitsP 2 c D + 2 * a0 := by
              nlinarith only [hz_base, hq4z, hq3kz, hnz, hc2kz, hδ0, hc1z, hxz]
            have : x + 4 ≤ unitsP 2 c D + 2 * a0 := by exact_mod_cast this
            omega
          · have hq3e : (q3 : ℤ) = 3 := by exact_mod_cast (by omega : q3 = 3)
            have hxc2 : (D.count 2 : ℤ) ≤ (x : ℤ) - 2 := by
              have : ((D.count 2 + 2 : ℕ) : ℤ) ≤ x := by
                exact_mod_cast (by have := hqA_fit x hxA hx4; omega : D.count 2 + 2 ≤ x)
              push_cast at this; linarith
            have h2 : 2 * (2 * k + 4 - D.count 2) ≤ 3 * (unitsP 2 c D + 2 * a0) := by
              have : 2 * (2 * (k : ℤ) + 4 - D.count 2) ≤ 3 * (unitsP 2 c D + 2 * a0) := by
                nlinarith only [hz_base, hq3e, hq3kz, hnz, hδ0, hc1z]
              have : ((2 * (2 * k + 4 - D.count 2) : ℕ) : ℤ) ≤ ((3 * (unitsP 2 c D + 2 * a0) : ℕ) : ℤ) := by omega
              exact_mod_cast this
            have h3 : x ≤ 3 * a0 + 4 * r + 1 ∨ r = D.count 2 := by dsimp [a0, r]; omega
            rcases h3 with hb' | hrc
            · have : 5 ≤ unitsP 2 c D + 2 * a0 := by omega
              omega
            · have : D.count 2 + 2 ≤ x := by have := hqA_fit x hxA hx4; omega
              omega
        exact ⟨by omega, by omega⟩
      · have hc2_1 : (D.count 2 : ℤ) ≤ 1 := by exact_mod_cast (by omega : D.count 2 ≤ 1)
        have h2q_sum : 2 * q3 - 1 ≤ unitsP 2 c D + 2 * a0 := by
          have : (2 * (q3 : ℤ) - 1) ≤ unitsP 2 c D + 2 * a0 := by
            nlinarith only [hz_base, hq3z, hq3kz, hnz, hc2_1, hδz, hc1z]
          have : ((2 * q3 - 1 : ℕ) : ℤ) ≤ ((unitsP 2 c D + 2 * a0 : ℕ) : ℤ) := by omega
          exact_mod_cast this
        have hx_sum : x + 4 ≤ unitsP 2 c D + 3 * a0 + 4 * r := by
          by_cases hq4 : 4 ≤ q3
          · have hq4z : (4 : ℤ) ≤ q3 := by exact_mod_cast hq4
            have : (x : ℤ) + 4 ≤ unitsP 2 c D + 2 * a0 := by
              nlinarith only [hz_base, hq4z, hq3kz, hnz, hc2_1, hδz, hc1z, hxz]
            have : x + 4 ≤ unitsP 2 c D + 2 * a0 := by exact_mod_cast this
            omega
          · have hq3e : (q3 : ℤ) = 3 := by exact_mod_cast (by omega : q3 = 3)
            have hδ0 : (δ : ℤ) = 0 := by
              have : δ = 0 := by dsimp [δ]; omega
              exact_mod_cast this
            have hlb : 4 * k + 6 ≤ 3 * (unitsP 2 c D + 2 * a0) := by
              have : 4 * (k : ℤ) + 6 ≤ 3 * (unitsP 2 c D + 2 * a0) := by
                nlinarith only [hz_base, hq3e, hq3kz, hnz, hc2_1, hδ0, hc1z]
              exact_mod_cast this
            have ha1 : 1 ≤ a0 := by dsimp [a0]; omega
            omega
        exact ⟨by omega, by omega⟩
    · -- a0 < D.count 1 ⇒ 3*a0 ≥ x AND r = 0!
      have ha_max : a0 = min ((x + 2) / 3) (x - 1) := by dsimp [a0] at ha_eq ⊢; omega
      have h3a_ge : x ≤ 3 * a0 := by dsimp [a0] at ha_max ⊢; omega
      have hr0 : r = 0 := by dsimp [r]; omega
      have h1 : x + 4 ≤ 3 * a0 + 4 * r + unitsP 2 c D := by omega
      have h2 : 2 * q3 + 2 * r ≤ 2 * x + unitsP 2 c D := by
        rw [hr0]; simp only [mul_zero, add_zero]
        by_cases hc2_2 : 2 ≤ D.count 2
        · have hx4 : 4 ≤ x := by
            by_contra! hlt4
            rcases (show x = 2 ∨ x = 3 by omega) with rfl | rfl
            · exact hno_2_c2 ⟨hxA, hc2_2⟩
            · exact hno_3_c2 ⟨hxA, hc2_2⟩
          have hxc2 : (D.count 2 : ℤ) ≤ (x : ℤ) - 2 := by
            have : ((D.count 2 + 2 : ℕ) : ℤ) ≤ x := by
              exact_mod_cast (by have := hqA_fit x hxA hx4; omega : D.count 2 + 2 ≤ x)
            push_cast at this; linarith
          have hδ0 : (δ : ℤ) = 0 := by
            have : δ = 0 := by dsimp [δ]; omega
            exact_mod_cast this
          have hxz4 : (4 : ℤ) ≤ x := by exact_mod_cast hx4
          have hmain : 6 * ((q3 : ℤ) - 2) * (n - D.count 2) + 2 * (q3 - 1) ≤ (5 * q3 - 2) * unitsP 2 c D := by
            nlinarith only [hz_base, h3c1, hδ0, hq3z]
          have : (2 * (q3 : ℤ)) ≤ 2 * x + unitsP 2 c D := by
            nlinarith only [hmain, hq3z, hq3kz, hnz, hxc2, hxz4]
          exact_mod_cast this
        · have hc2_1 : D.count 2 ≤ 1 := by omega
          have ⟨huD_2q, _⟩ := rich_c2_le1_u_lb hc hs hb hK legD hDpos hrich hc2_1 hq3_ge3 hq3k hge3 hδ_bound
          omega
      exact ⟨h1, h2⟩
  let needS := max (q3 + a0 + 2 * r - x) ((q3 + 2 - unitsP 2 c B + 2) / 3)
  have hneed_lt : needS < q3 := by
    have har : a0 + 2 * r ≤ x - 1 := by dsimp [r]; omega
    exact max_lt (by omega) (by omega)
  obtain ⟨ap, dp, hapB, hdpB, hge_ap, hlt_ap, hfitB_ap, hwt_ap⟩ :=
    exists_pairBag_range huB hc1B (by omega : q3 - 1 ≤ B.count 1 + 2 * B.count 2) hzeroB hq3_ge3 hneed_lt
  have hwt_bound : 3 * ap + 4 * dp ≤ max (q3 + 4) (3 * (q3 + a0 + 2 * r - x)) := by
    refine le_trans hwt_ap ?_
    dsimp [needS]; omega
  exact no_three_row_adb h hA hB hD hAB hAD hBD bad hxA eD hapB hdpB
    (by dsimp [a0, r]; omega) (by dsimp [a0, r]; omega) (by dsimp [a0, r]; omega)
    hlt_ap hfitB_ap (by omega) (by omega)

/-- Helper: kill `D` rich when `D.count 2 < k` and `∃ q ∈ D, 3 ≤ q` (and direct swap failed). -/
lemma no_A_D_q3 (hc : c = 3 * n + b) (hs : s = n + b) (_hb1 : 1 ≤ b) (hb : b ≤ n)
    (hK : 2 * (2 + k) ≤ n) (width : ∀ X ∈ P, ∀ x ∈ X, x ≤ k)
    (h : BestP 2 c s P) (hA : A ∈ P) (hB : B ∈ P) {D : Bag} (hD : D ∈ P)
    (hAB : A ≠ B) (hAD : A ≠ D) (hBD : B ≠ D)
    (over : s + c < A.sum + weightP 2 A) (hDpos : s ≤ D.sum) (bad : B.sum < s)
    (huB : unitsP 2 c B ≤ 2) (hrich : 3 * D.count 1 < unitsP 2 c D)
    (hc2D_lt : D.count 2 < k) (h3D_ex : ∃ q ∈ D, 3 ≤ q) : False := by
  have legA := h.ok A hA; have legB := h.ok B hB; have legD := h.ok D hD
  have hδu := over_avg_delta_ge_two hc hs legA over
  have hApos : s < A.sum := by omega
  have ⟨hc1B, _⟩ := bad_small_units_ones hc hs hb legB bad huB
  have ⟨_, h12b⟩ := bad_small_units_12 hc hs hb hK legB bad huB
  have hzeroB : unitsP 2 c B = 0 → 4 ≤ B.count 1 := fun h0 => (bad_zero_units hc hs hb legB bad h0).2.2
  have huD1 : 1 ≤ unitsP 2 c D := by omega
  -- Shortcut 1: if dD ≥ 1 and c2D ≥ 2, direct D swap kills (D, B)!
  by_cases hdD_c2 : s + 1 ≤ D.sum ∧ 2 ≤ D.count 2
  · have h2mD : 2 ∈ D := Multiset.count_pos.mp (by omega)
    by_cases huB0 : unitsP 2 c B = 0
    · have hc1B4 := hzeroB huB0
      obtain ⟨U2, eU2⟩ := extract_rep hdD_c2.2
      exact no_donor_swap_two_pairBag h hD hB hDpos bad
        (q1 := 2) (q2 := 2) (a := 3) (d := 0) (U := U2)
        (by simpa [Multiset.replicate_succ] using eU2) (by omega) (Nat.zero_le _)
        (by omega) (by omega) (by omega) (by omega)
    · exact no_donor_direct hc hs hb hK h hD hB hDpos bad huB huD1 h2mD le_rfl (by omega)
        (Or.inr (by omega)) (Or.inr (Or.inr (by omega))) (by omega)
  -- Shortcut 2: if ∃ q ∈ A with 4 ≤ q ≤ c2D + 1, kill_q_ge4 kills (A, B, D)!
  by_cases hqA_fit : ∃ q ∈ A, 4 ≤ q ∧ q ≤ D.count 2 + 1
  · obtain ⟨q, hq, hq4, hqfit⟩ := hqA_fit
    by_cases huB0 : unitsP 2 c B = 0
    · have hc1B4 := hzeroB huB0
      exact kill_q_ge4_uB0 hc hs hb h hA hB hD hAB hAD hBD over hDpos bad huD1 (by omega) hq hq4 hqfit
    · exact kill_q_ge4_uB1 hc hs hb h hA hB hD hAB hAD hBD over hDpos bad (by omega) huD1 hc1B hq hq4 hqfit
  push Not at hqA_fit
  have hno_2_c2 : ¬ (2 ∈ A ∧ 2 ≤ D.count 2) := by
    rintro ⟨h2A, hc2_2⟩
    by_cases huB0 : unitsP 2 c B = 0
    · have hc1B4 := hzeroB huB0
      have huD2 : 2 ≤ unitsP 2 c D := by
        by_cases hc10 : D.count 1 = 0
        · have hDs : D.sum = s := by omega
          have h3D := card_le_sum_add_count2 legD.pos hc10
          have hcapD := legD.cap; unfold unitsP weightP at hcapD ⊢; rw [hc, hs] at *; omega
        · omega
      exact no_three_row_2_uB0 h hA hB hD hAB hAD hBD (by omega) bad h2A (by omega)
        (Multiset.count_pos.mp (by omega)) huD2
    · exact no_swap_one_gen h hA hB hApos bad h2A (Multiset.count_pos.mp hc1B) (by omega) (by omega) (by omega)
  have hno_3_c2 : ¬ (3 ∈ A ∧ 2 ≤ D.count 2) := by
    rintro ⟨h3A, hc2_2⟩
    by_cases huB0 : unitsP 2 c B = 0
    · have hc1B4 := hzeroB huB0
      have huD3 : 3 ≤ unitsP 2 c D := by
        by_cases hc10 : D.count 1 = 0
        · have hDs : D.sum = s := by omega
          have h3D := card_le_sum_add_count2 legD.pos hc10
          have hcapD := legD.cap; unfold unitsP weightP at hcapD ⊢; rw [hc, hs] at *; omega
        · omega
      exact no_three_row_3_uB0 h hA hB hD hAB hAD hBD (by omega) hDpos bad h3A (by omega) hc2_2 huD3
    · exact no_three_row_3_2_uB1 h hA hB hD hAB hAD hBD (by omega) hDpos bad h3A hc1B (by omega) hc2_2
  have hno_1_c2 : ¬ (1 ∈ A ∧ 2 ≤ D.count 2 ∧ 4 ≤ unitsP 2 c D) := by
    rintro ⟨h1A, hc2_2, huD4⟩
    have hBinfo : 3 ≤ B.count 1 ∨ (1 ≤ unitsP 2 c B ∧ 1 ≤ B.count 1) := by
      by_cases huB0 : unitsP 2 c B = 0
      · exact Or.inl (by have := hzeroB huB0; omega)
      · exact Or.inr ⟨by omega, hc1B⟩
    exact no_A_1_D2 h hA hB hD hAB hAD hBD (by omega) hDpos bad h1A hc2_2 huD4 hBinfo
  -- Pick q3 := min {z ∈ D | 3 ≤ z}.
  let D3 := D.filter (fun z => 3 ≤ z)
  have hD3ne : D3 ≠ 0 := by
    obtain ⟨q, hq, hq3⟩ := h3D_ex
    intro e; have : q ∈ D3 := Multiset.mem_filter.mpr ⟨hq, hq3⟩
    rw [e] at this; simp at this
  obtain ⟨q3, hq3_f, hmin3⟩ := exists_min_mem hD3ne
  have hq3D : q3 ∈ D := (Multiset.mem_filter.mp hq3_f).1
  have hq3_ge3 : 3 ≤ q3 := (Multiset.mem_filter.mp hq3_f).2
  have hq3k : q3 ≤ k := width D hD q3 hq3D
  have hge3 : ∀ z ∈ D, 3 ≤ z → q3 ≤ z := fun z hz h3 => hmin3 z (Multiset.mem_filter.mpr ⟨hz, h3⟩)
  by_cases hkeep3 : s + q3 ≤ D.sum + (q3 + 2 - unitsP 2 c B + 2) / 3
  · by_cases hmod3 : q3 % 3 ≠ 2 ∨ 2 ≤ unitsP 2 c D ∨ 1 ≤ unitsP 2 c B
    · exact no_donor_direct hc hs hb hK h hD hB hDpos bad huB huD1 hq3D (by omega) hq3k
        (Or.inl hq3_ge3) hmod3 hkeep3
    · push Not at hmod3
      have huB0 : unitsP 2 c B = 0 := by omega
      have huD_eq1 : unitsP 2 c D = 1 := by omega
      have hc1D0 : D.count 1 = 0 := by omega
      have hc2D_1 : D.count 2 ≤ 1 := by
        by_contra! hge2; exact hdD_c2 ⟨by omega, hge2⟩
      exact no_donor_uB0_uD1_mod2 hc hs hb hK width h hD hB hDpos bad huB0 huD_eq1 hc1D0 hc2D_1
        hq3D hq3_ge3 hq3k hmod3.1 hge3 hkeep3
  have hlt_keep : D.sum + (q3 + 2 - unitsP 2 c B + 2) / 3 < s + q3 := lt_of_not_ge hkeep3
  by_cases hmod0_2 : unitsP 2 c B = 2 ∧ 3 * (D.sum - s) = 2 * q3 - 3
  · exact no_donor_uB2_mod0 hc hs hb hK h hD hB hDpos bad hmod0_2.1 huD1 hq3D hq3_ge3 hq3k hmod0_2.2
  have hδ_bound : 3 * (D.sum - s) ≤ 2 * q3 - 4 := by omega
  by_cases hc1D0 : D.count 1 = 0
  · exact no_A_D_q3_c1_zero hc hs hb hK width h hA hB hD hAB hAD hBD over hDpos bad huB hc1B (by omega)
      hzeroB hc1D0 hc2D_lt hdD_c2 hqA_fit hno_2_c2 hno_3_c2 hno_1_c2 hq3D hq3_ge3 hq3k hge3 hδ_bound
  · exact no_A_D_q3_c1_pos hc hs hb hK width h hA hB hD hAB hAD hBD over hDpos bad huB hc1B (by omega)
      hzeroB hrich (by omega) hc2D_lt hdD_c2 hqA_fit hno_2_c2 hno_3_c2 hno_1_c2 hq3D hq3_ge3 hq3k hge3 hδ_bound

/-- Main `u_B ≤ 2` elimination: no over-average row `A` and bad row `B` with `u_B ≤ 2`
can coexist in a `BestP 2 c s P` minimizer (when every rich row `D` has `s ≤ D.sum`). -/
lemma no_over_avg_uB_le2 {m : ℕ} (y : ℕ → ℕ)
    (hc : c = 3 * n + b) (hs : s = n + b) (hb1 : 1 ≤ b) (hb : b ≤ n)
    (hK : 2 * (2 + k) ≤ n) (width : ∀ X ∈ P, ∀ x ∈ X, x ≤ k)
    (h12 : y 2 ≤ y 1) (h23 : P.sum.count 1 ≤ y 2)
    (mass : ∑ v ∈ range (2 + k + 1), y v = n * m)
    (wt : ∑ v ∈ range (2 + k + 1), v * y v = c * m)
    (hm : P.card = m) (hsum : P.sum = bandP 2 k y)
    (h : BestP 2 c s P) (hA : A ∈ P) (hB : B ∈ P)
    (over : s + c < A.sum + weightP 2 A) (bad : B.sum < s)
    (huB : unitsP 2 c B ≤ 2)
    (hD_good : ∀ D ∈ P, 3 * D.count 1 < unitsP 2 c D → s ≤ D.sum) : False := by
  have legA := h.ok A hA; have legB := h.ok B hB
  have hδu := over_avg_delta_ge_two hc hs legA over
  have hApos : s < A.sum := by omega
  have hAB : A ≠ B := by intro e; rw [e] at hApos; omega
  have ⟨hc1B, _⟩ := bad_small_units_ones hc hs hb legB bad huB
  obtain ⟨D, hD, hrich⟩ := exists_rich_donor y (s := s) (by rw [hc, hs]; ring) h12 h23 mass wt hm hsum h.ok hB huB hc1B
  have hDpos : s ≤ D.sum := hD_good D hD hrich
  have hBD : B ≠ D := by intro e; rw [e] at bad; omega
  have huD1 : 1 ≤ unitsP 2 c D := by omega
  by_cases hAD : A = D
  · subst hAD
    have hzeroB : unitsP 2 c B = 0 → 4 ≤ B.count 1 := fun h0 => (bad_zero_units hc hs hb legB bad h0).2.2
    by_cases h22 : unitsP 2 c B = 0 ∧ 2 ≤ A.count 2
    · obtain ⟨U2, eU2⟩ := extract_rep h22.2
      have hc1B4 := hzeroB h22.1
      exact no_donor_swap_two_pairBag h hA hB hDpos bad
        (q1 := 2) (q2 := 2) (a := 3) (d := 0) (U := U2)
        (by simpa [Multiset.replicate_succ] using eU2) (by omega) (Nat.zero_le _)
        (by omega) (by omega) (by omega) (by omega)
    by_cases h2_pos : 1 ≤ unitsP 2 c B ∧ 2 ∈ A
    · have h2k : 2 ≤ k := width A hA 2 h2_pos.2
      exact no_donor_direct hc hs hb hK h hA hB hDpos bad huB huD1 h2_pos.2 le_rfl h2k
        (Or.inr h2_pos.1) (Or.inr (Or.inr h2_pos.1))
        (by have : 1 ≤ (2 + 2 - unitsP 2 c B + 2) / 3 := by omega
            omega)
    have hc2_1 : A.count 2 ≤ 1 := by
      by_cases huB0 : unitsP 2 c B = 0
      · by_contra! hge2; exact h22 ⟨huB0, hge2⟩
      · have : 2 ∉ A := fun hm => h2_pos ⟨by omega, hm⟩
        have := Multiset.count_eq_zero.mpr this; omega
    have h3A_ex : ∃ q ∈ A, 3 ≤ q := by
      by_contra! hle2
      have hsum_le : ∀ X : Bag, Pos X → (∀ x ∈ X, x < 3) → X.sum ≤ X.card + X.count 2 := by
        intro X hX h3
        induction X using Multiset.induction_on with
        | empty => simp
        | cons a R ih =>
          obtain ⟨ha, hR⟩ := pos_cons.mp hX
          have ha3 := h3 a (by simp)
          have hih := ih hR (fun y hy => h3 y (by simp [hy]))
          rw [Multiset.sum_cons, Multiset.card_cons, Multiset.count_cons]
          rcases (show a = 1 ∨ a = 2 by omega) with rfl | rfl <;> simp <;> omega
      have hA_le := hsum_le A legA.pos hle2
      have hcapA := legA.cap; unfold weightP at hcapA; rw [hc, hs] at *; omega
    let A3 := A.filter (fun z => 3 ≤ z)
    have hA3ne : A3 ≠ 0 := by
      obtain ⟨q, hq, hq3⟩ := h3A_ex
      intro e; have : q ∈ A3 := Multiset.mem_filter.mpr ⟨hq, hq3⟩
      rw [e] at this; simp at this
    obtain ⟨q3, hq3_f, hmin3⟩ := exists_min_mem hA3ne
    have hq3A : q3 ∈ A := (Multiset.mem_filter.mp hq3_f).1
    have hq3_ge3 : 3 ≤ q3 := (Multiset.mem_filter.mp hq3_f).2
    have hq3k : q3 ≤ k := width A hA q3 hq3A
    have hge3 : ∀ z ∈ A, 3 ≤ z → q3 ≤ z := fun z hz h3 => hmin3 z (Multiset.mem_filter.mpr ⟨hz, h3⟩)
    by_cases hkeep3 : s + q3 ≤ A.sum + (q3 + 2 - unitsP 2 c B + 2) / 3
    · by_cases hmod3 : q3 % 3 ≠ 2 ∨ 2 ≤ unitsP 2 c A ∨ 1 ≤ unitsP 2 c B
      · exact no_donor_direct hc hs hb hK h hA hB hDpos bad huB huD1 hq3A (by omega) hq3k
          (Or.inl hq3_ge3) hmod3 hkeep3
      · push Not at hmod3
        exact no_donor_uB0_uD1_mod2 hc hs hb hK width h hA hB hDpos bad
          (by omega) (by omega) (by omega) hc2_1 hq3A hq3_ge3 hq3k hmod3.1 hge3 hkeep3
    · have hlt_keep : A.sum + (q3 + 2 - unitsP 2 c B + 2) / 3 < s + q3 := lt_of_not_ge hkeep3
      by_cases hmod0_2 : unitsP 2 c B = 2 ∧ 3 * (A.sum - s) = 2 * q3 - 3
      · exact no_donor_uB2_mod0 hc hs hb hK h hA hB hDpos bad hmod0_2.1 huD1 hq3A hq3_ge3 hq3k hmod0_2.2
      have hδ_bound : 3 * (A.sum - s) ≤ 2 * q3 - 4 := by omega
      have ⟨h2q, h5⟩ := rich_c2_le1_u_lb hc hs hb hK legA hDpos hrich hc2_1 hq3_ge3 hq3k hge3 hδ_bound
      omega
  · by_cases hc2D_big : k ≤ D.count 2
    · exact no_A_D_c2D_big hc hs hb1 hb width h hA hB hD hAB hAD hBD over hDpos bad huB huD1 hc2D_big
    · push Not at hc2D_big
      by_cases h3D_ex : ∃ q ∈ D, 3 ≤ q
      · exact no_A_D_q3 hc hs hb1 hb hK width h hA hB hD hAB hAD hBD over hDpos bad huB hrich hc2D_big h3D_ex
      · push Not at h3D_ex
        exact no_A_D_only12 hc hs hb hK width h hA hB hD hAB hAD hBD over hDpos bad huB hrich hc2D_big (fun z hz => by have := h3D_ex z hz; omega)

/-- Helper: in a `BestP 2 c s P` minimizer, a bad row `B` (`1 ∈ B, u_B ≤ 2`) and a bad row `D`
(`1 ∉ D, u_D = 3`) cannot coexist with an over-average row `A`. -/
lemma no_bad_has1_and_bad_u3_no1 (hc : c = 3 * n + b) (hs : s = n + b) (hb : b ≤ n)
    (hK : 2 * (2 + k) ≤ n) (width : ∀ X ∈ P, ∀ x ∈ X, x ≤ k)
    (h : BestP 2 c s P) (hA : A ∈ P) (hB : B ∈ P) {D : Bag} (hD : D ∈ P)
    (over : s + c < A.sum + weightP 2 A) (badB : B.sum < s) (badD : D.sum < s)
    (huB : unitsP 2 c B ≤ 2) (hc1B : 1 ≤ B.count 1)
    (huD : unitsP 2 c D = 3) (hc1D : D.count 1 = 0) : False := by
  have legA := h.ok A hA; have legB := h.ok B hB; have legD := h.ok D hD
  have hδu := over_avg_delta_ge_two hc hs legA over
  have hApos : s < A.sum := by omega
  have hAne : A ≠ 0 := by intro e; rw [e] at hApos; simp at hApos
  have hAB : A ≠ B := by intro e; rw [e] at hApos; omega
  have hAD : A ≠ D := by intro e; rw [e] at hApos; omega
  have hBD : B ≠ D := by intro e; rw [e] at hc1B; omega
  have h2D_le := two_card_le_sum_no1 legD.pos hc1D
  have h3D := card_le_sum_add_count2 legD.pos hc1D
  have hcapD := legD.cap
  have hc2D_big : n - 2 ≤ D.count 2 := by
    unfold unitsP at huD; unfold weightP at hcapD huD; rw [hc, hs] at *; omega
  by_cases h2A : 2 ∈ A
  · by_cases huB0 : unitsP 2 c B = 0
    · have hc1B4 := (bad_zero_units hc hs hb legB badB huB0).2.2
      exact no_three_row_2_uB0 h hA hB hD hAB hAD hBD (by omega) badB h2A (by omega)
        (Multiset.count_pos.mp (by omega)) (by omega)
    · exact no_swap_one_gen h hA hB hApos badB h2A (Multiset.count_pos.mp hc1B) (by omega) (by omega) (by omega)
  · obtain ⟨x, hxA, hminA⟩ := exists_min_mem hAne
    have hx1 : 1 ≤ x := legA.pos x hxA
    have hxk : x ≤ k := width A hA x hxA
    by_cases hxe1 : x = 1
    · exact no_direct_drop h hA hD badD (hxe1 ▸ hxA) (by omega) (by omega)
    have hx3 : 3 ≤ x := by
      have : x ≠ 2 := fun e => h2A (e ▸ hxA)
      omega
    have hxδ := over_avg_min_le_delta hc hs hb hK legA hδu hx3 hxk hminA
    let d := (x + 2 - 3 + 3) / 4
    exact no_swap_pairBag h hA hD hApos badD hxA (a := 0) (d := d) (Nat.zero_le _)
      (by dsimp [d]; omega) (by dsimp [d]; omega) (by dsimp [d]; omega)
      (by dsimp [d]; omega) (by dsimp [d]; omega)

/-- Main length-repair theorem for `Shift-by-2` (`2 * (2 + k) ≤ n`, `3 * n < c ≤ 4 * n`):
produces a legal `p = 2` pool of `m` blocks summing to `bandP 2 k y` with `s ≤ B.sum` for ALL `B ∈ P`. -/
theorem repair_length_two {k m n b c s : ℕ} (y : ℕ → ℕ)
    (hc : c = 3 * n + b) (hs : s = n + b) (hb1 : 1 ≤ b) (hb : b ≤ n)
    (hK : 2 * (2 + k) ≤ n)
    (hy : ∀ v, v < 2 + k → y (v + 1) ≤ y v)
    (mass : ∑ v ∈ range (2 + k + 1), y v = n * m)
    (wt : ∑ v ∈ range (2 + k + 1), v * y v = c * m) :
    ∃ P : Pool, P.card = m ∧ P.sum = bandP 2 k y ∧ ∀ B ∈ P, LegalP 2 c B ∧ s ≤ B.sum := by
  have hck : 2 + k ≤ c := by omega
  obtain ⟨R, hRcard, hRsum, hRok⟩ := initialP (p := 2) (by omega : 1 ≤ 2) y hck (fun v _ hv => hy v hv) wt
  obtain ⟨P, hPcard, hPsum, hBest⟩ := minimizeP (p := 2) (c := c) (s := s) R hRok
  have hcard : P.card = m := hPcard.trans hRcard
  have hsum : P.sum = bandP 2 k y := hPsum.trans hRsum
  have havg : (s + c) * P.card ≤ P.sum.sum + weightP 2 P.sum := by
    rw [hcard, hsum]
    exact raw_avg_p y (fun v hv => hy v (by omega)) (by omega) mass wt
  have hfits : Fits k P := by
    intro i hi
    rw [hsum] at hi
    unfold bandP at hi
    rw [Multiset.mem_sum] at hi
    obtain ⟨j, hj, hij⟩ := hi
    have := (Multiset.mem_replicate.mp hij).2
    have := mem_range.mp hj
    omega
  have width : ∀ X ∈ P, ∀ x ∈ X, x ≤ k := fun X hX x hx => inside hfits hX x hx
  have hcnt_band : ∀ j < k, (bandP 2 k y).count (j + 1) = y (2 + 1 + j) := by
    intro j hj
    unfold bandP
    rw [Multiset.count_sum', Finset.sum_eq_single j]
    · simp
    · intro i _ hne
      rw [Multiset.count_replicate, if_neg (by omega)]
    · intro habs; exact absurd (mem_range.mpr hj) habs
  have h23 : P.sum.count 1 ≤ y 2 := by
    rw [hsum]
    by_cases hk1 : 1 ≤ k
    · rw [hcnt_band 0 hk1]; exact hy 2 (by omega)
    · have h0 : (bandP 2 k y).count 1 = 0 := by
        refine Multiset.count_eq_zero.mpr fun hm => ?_
        unfold bandP at hm; rw [Multiset.mem_sum] at hm
        obtain ⟨j, hj, _⟩ := hm; have := mem_range.mp hj; omega
      omega
  have h34 : P.sum.count 2 ≤ P.sum.count 1 := by
    rw [hsum]
    by_cases hk2 : 2 ≤ k
    · rw [hcnt_band 1 (by omega), hcnt_band 0 (by omega)]
      exact hy 3 (by omega)
    · have h0 : (bandP 2 k y).count 2 = 0 := by
        refine Multiset.count_eq_zero.mpr fun hm => ?_
        unfold bandP at hm; rw [Multiset.mem_sum] at hm
        obtain ⟨j, hj, hmj⟩ := hm
        have := (Multiset.mem_replicate.mp hmj).2
        have := mem_range.mp hj; omega
      omega
  -- Phase 1: rule out ALL bad rows containing `1`.
  have hno1_bad : ∀ B ∈ P, B.sum < s → B.count 1 = 0 := by
    intro B hB bad
    by_contra hne0
    have hc1B : 1 ≤ B.count 1 := by omega
    obtain ⟨A, hA, over⟩ := average_rawP havg hB (hBest.ok B hB) bad
    by_cases huB3 : 3 ≤ unitsP 2 c B
    · exact no_over_avg_uB_ge3_has1 hc hs hb hK width hBest hA hB over bad huB3 hc1B
    · have huB2 : unitsP 2 c B ≤ 2 := by omega
      have hD_good : ∀ D ∈ P, 3 * D.count 1 < unitsP 2 c D → s ≤ D.sum := by
        intro D hD hrich
        by_contra! hDbad
        have hDB_0 : D.count 1 = 0 := by
          by_contra hd1
          exact no_over_avg_uB_ge3_has1 hc hs hb hK width hBest hA hD over hDbad
            (by omega) (by omega)
        by_cases h4 : 4 ≤ unitsP 2 c D
        · exact no_over_avg_uB_ge4_no1 hc hs hb hK width hBest hA hD over hDbad h4 hDB_0
        · have h3 : unitsP 2 c D = 3 := by
            have legD := hBest.ok D hD
            have h2D := two_card_le_sum_no1 legD.pos hDB_0
            have hcapD := legD.cap
            unfold unitsP at h4 ⊢; unfold weightP at hcapD h4 ⊢; rw [hc, hs] at *; omega
          exact no_bad_has1_and_bad_u3_no1 hc hs hb hK width hBest hA hB hD over bad hDbad huB2 hc1B h3 hDB_0
      exact no_over_avg_uB_le2 y hc hs hb1 hb hK width (hy 1 (by omega)) h23 mass wt hcard hsum
        hBest hA hB over bad huB2 hD_good
  -- Phase 2: rule out ALL bad rows (now every bad row has `1 ∉ B`, so `u_B ≥ 3`!).
  refine ⟨P, hcard, hsum, fun B hB => ⟨hBest.ok B hB, ?_⟩⟩
  by_contra! bad
  have hc10 : B.count 1 = 0 := hno1_bad B hB bad
  obtain ⟨A, hA, over⟩ := average_rawP havg hB (hBest.ok B hB) bad
  by_cases huB4 : 4 ≤ unitsP 2 c B
  · exact no_over_avg_uB_ge4_no1 hc hs hb hK width hBest hA hB over bad huB4 hc10
  · by_cases huB3 : unitsP 2 c B = 3
    · exact no_over_avg_uB_eq3_no1 hc hs hb hK width h34 hno1_bad hBest hA hB over bad huB3 hc10
    · have ⟨hc1B, _⟩ := bad_small_units_ones hc hs hb (hBest.ok B hB) bad (by omega)
      omega

end TwoStruct

end ShiftTwo
