import ShiftTwoCore
import Fill

/-!
Exact `{0, 1, 2}` completion theorem for `Shift-by-2` (`p = 2`, `K = k + 2`, `2 * n ≤ c`).
Reduces Denewade 2.27 for `c = 3 * n + b` (in fact any `c ≥ 2 * n`) to a legal
`Shift-by-2` pool `P` satisfying:
1. `∀ B ∈ P, weightP 2 B ≤ c` (part of `LegalP 2 c B`),
2. `∀ B ∈ P, s ≤ B.sum` (where `s = c - 2 * n`),
3. `(P.map (fun B => deltaP s B % 2)).sum ≤ y 1` (parity),
4. `(P.map (fun B => weightP 1 B - (c - n))).sum ≤ y 0` (zero-budget;
   equivalently `(P.map (fun B => (c - n) - weightP 1 B)).sum ≤ y 2`).

Also connects directly to the `R3.H1.R1.H3` tag-array shape.
-/
namespace ShiftTwo
open Finset OMA.S_finance_monotone_count_vector_blocks

/-- Lifting a bag of `2`-shifted indices `i = v - 2` back to original values `v`. -/
def liftTwo (B : Bag) : Bag := B.map (· + 2)

lemma liftTwo_card (B : Bag) : (liftTwo B).card = B.card := by
  simp [liftTwo]

lemma liftTwo_sum (B : Bag) : (liftTwo B).sum = weightP 2 B := by
  unfold liftTwo weightP
  induction B using Multiset.induction_on with
  | empty => simp
  | cons x B ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, Multiset.card_cons, ih]
    ring

lemma liftTwo_add (A B : Bag) : liftTwo (A + B) = liftTwo A + liftTwo B := by
  simp [liftTwo]

lemma liftTwo_bandP (k : ℕ) (y : ℕ → ℕ) :
    liftTwo (bandP 2 k y) = ∑ i ∈ range k, Multiset.replicate (y (3 + i)) (3 + i) := by
  unfold liftTwo bandP
  let L : Bag →+ Bag :=
    { toFun := Multiset.map (· + 2)
      map_zero' := by simp
      map_add' := by intros; simp }
  change L (∑ i ∈ range k, Multiset.replicate (y (2 + 1 + i)) (i + 1)) = _
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  change Multiset.map (· + 2) (Multiset.replicate (y (2 + 1 + i)) (i + 1)) = _
  rw [Multiset.map_replicate, show i + 1 + 2 = 3 + i by omega, show 2 + 1 + i = 3 + i by omega]

lemma countMultiset_split_two (k : ℕ) (y : ℕ → ℕ) :
    Fill.low (y 0) (y 1) (y 2) + liftTwo (bandP 2 k y) = countMultiset (k + 2) y := by
  rw [liftTwo_bandP]
  unfold countMultiset Fill.low
  rw [show k + 2 + 1 = 3 + k by omega, sum_range_add]
  congr 1
  simp [sum_range_succ, add_assoc]

/-- Turn a `Pool` of cardinality `m` into a `Fin m → Bag` preserving the multiset union
and any additive summary function. -/
lemma pool_to_fin {m : ℕ} (P : Pool) (hm : P.card = m) :
    ∃ f : Fin m → Bag,
      (∀ i, f i ∈ P) ∧
      (∑ i, f i) = P.sum ∧
      ∀ g : Bag → ℕ, (∑ i, g (f i)) = (P.map g).sum := by
  have hlen : P.toList.length = m := by simpa using hm
  let f : Fin m → Bag := fun i => P.toList.get ⟨i.val, by omega⟩
  have hlist : List.ofFn f = P.toList := by
    refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
    simp [f]
  have hcoe : (↑(List.ofFn f) : Pool) = P := by
    rw [hlist, Multiset.coe_toList]
  have list_sum_fin {α : Type} [AddCommMonoid α] (l : List α) :
      (∑ i : Fin l.length, l.get i) = l.sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      change (∑ i : Fin (l.length + 1), (a :: l).get i) = (a :: l).sum
      rw [Fin.sum_univ_succ, List.sum_cons]
      simp
  refine ⟨f, fun i => Multiset.mem_toList.mp (List.get_mem _ _), ?_, fun g => ?_⟩
  · have hsum_l : (∑ i : Fin (List.ofFn f).length, (List.ofFn f).get i) = (List.ofFn f).sum :=
      list_sum_fin (List.ofFn f)
    have hidx : (∑ i : Fin m, f i) = ∑ i : Fin (List.ofFn f).length, (List.ofFn f).get i := by
      let e : Fin m ≃ Fin (List.ofFn f).length := finCongr (by simp)
      refine Fintype.sum_equiv e _ _ fun i => ?_
      simp [e]
    rw [hidx, hsum_l, ← Multiset.sum_coe, hcoe]
  · have hsum_l : (∑ i : Fin ((List.ofFn f).map g).length, ((List.ofFn f).map g).get i) =
        ((List.ofFn f).map g).sum := list_sum_fin ((List.ofFn f).map g)
    have hidx : (∑ i : Fin m, g (f i)) =
        ∑ i : Fin ((List.ofFn f).map g).length, ((List.ofFn f).map g).get i := by
      let e : Fin m ≃ Fin ((List.ofFn f).map g).length := finCongr (by simp)
      refine Fintype.sum_equiv e _ _ fun i => ?_
      simp [e]
    rw [hidx, hsum_l, ← Multiset.sum_coe, ← Multiset.map_coe, hcoe]

/-- Exact equivalence between the `y 0` zero-budget form and the `y 2` two-budget form
whenever `P.card = m`, `P.sum = bandP 2 k y`, and `s + 2 * n = c`. -/
lemma budget_zero_iff_two {k m n c s : ℕ} {P : Pool} (y : ℕ → ℕ)
    (hs : s + 2 * n = c)
    (mass : ∑ v ∈ range (2 + k + 1), y v = n * m)
    (wt : ∑ v ∈ range (2 + k + 1), v * y v = c * m)
    (hm : P.card = m) (hsum : P.sum = bandP 2 k y) :
    (P.map (fun B => weightP 1 B - (c - n))).sum ≤ y 0 ↔
    (P.map (fun B => (c - n) - weightP 1 B)).sum ≤ y 2 := by
  obtain ⟨hS, hC, _⟩ := momentsP (p := 2) y hs mass wt
  simp only [sum_range_succ, sum_range_zero, zero_add] at hS hC
  have hW1 : (P.map (weightP 1)).sum = weightP 1 P.sum := (weightP_sum 1 P).symm
  have hW1_eq : weightP 1 P.sum + y 2 = (c - n) * m + y 0 := by
    rw [hsum]
    unfold weightP
    have hcn : (c - n) * m + n * m = c * m := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hsn : s * m + 2 * (n * m) = c * m := by
      rw [← hs, Nat.add_mul]; ring
    omega
  have hbal : ∀ Q : Pool,
      (Q.map (fun B => weightP 1 B - (c - n))).sum + (c - n) * Q.card =
      (Q.map (fun B => (c - n) - weightP 1 B)).sum + (Q.map (weightP 1)).sum := by
    intro Q
    induction Q using Multiset.induction_on with
    | empty => simp
    | cons B Q ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.mul_succ]
      omega
  have hB := hbal P
  rw [hm, hW1] at hB
  omega

/-- Row-level algebraic translation between `Shift-by-2` indices and `Fill.finish` tags. -/
lemma row_identities {n c s : ℕ} {B : Bag}
    (hs : s + 2 * n = c) (cap : weightP 2 B ≤ c) (ge : s ≤ B.sum) :
    (liftTwo B).card ≤ n ∧
    (liftTwo B).sum ≤ c ∧
    c - (liftTwo B).sum ≤ 2 * (n - (liftTwo B).card) ∧
    (n - (liftTwo B).card) - (c - (liftTwo B).sum) = weightP 1 B - (c - n) ∧
    (c - (liftTwo B).sum) % 2 = deltaP s B % 2 := by
  rw [liftTwo_card, liftTwo_sum]
  unfold weightP deltaP at *
  have hcard : B.card ≤ n := by omega
  have hpar : (c - (B.sum + 2 * B.card)) + (B.sum - s) = 2 * (n - B.card) := by omega
  refine ⟨hcard, cap, by omega, by omega, ?_⟩
  have hmod : ((c - (B.sum + 2 * B.card)) + (B.sum - s)) % 2 = 0 := by
    rw [hpar]; omega
  omega

/-- Direct bridge to the `R3.H1.R1.H3` tag-array statement. -/
theorem fill_two_tags {k m n c s : ℕ} {P : Pool} (y : ℕ → ℕ)
    (hs : s + 2 * n = c)
    (hm : P.card = m) (hsum : P.sum = bandP 2 k y)
    (ok : ∀ B ∈ P, LegalP 2 c B)
    (ge : ∀ B ∈ P, s ≤ B.sum)
    (odd : (P.map (fun B => deltaP s B % 2)).sum ≤ y 1)
    (zeros : (P.map (fun B => weightP 1 B - (c - n))).sum ≤ y 0) :
    ∃ t : Fin m → Multiset ℕ,
      (∑ i, t i) = ∑ v ∈ range k, Multiset.replicate (y (3 + v)) (3 + v) ∧
      (∀ i, (t i).sum ≤ c) ∧
      (∑ i, (c - (t i).sum) % 2) ≤ y 1 ∧
      (∑ i, ((n - (t i).card) - (c - (t i).sum))) ≤ y 0 ∧
      (∀ i, c + 2 * (t i).card ≤ 2 * n + (t i).sum) := by
  obtain ⟨f, hmem, hfsum, hfg⟩ := pool_to_fin P hm
  let t : Fin m → Multiset ℕ := fun i => liftTwo (f i)
  have hrow (i : Fin m) := row_identities hs (ok (f i) (hmem i)).cap (ge (f i) (hmem i))
  refine ⟨t, ?_, fun i => (hrow i).2.1, ?_, ?_, fun i => ?_⟩
  · calc
      ∑ i, t i = ∑ i, liftTwo (f i) := rfl
      _ = liftTwo (∑ i, f i) := by
        let L : Bag →+ Bag :=
          { toFun := Multiset.map (· + 2)
            map_zero' := by simp
            map_add' := by intros; simp }
        exact (map_sum L f univ).symm
      _ = liftTwo (bandP 2 k y) := by rw [hfsum, hsum]
      _ = _ := liftTwo_bandP k y
  · calc
      (∑ i, (c - (t i).sum) % 2) = ∑ i, deltaP s (f i) % 2 :=
        sum_congr rfl fun i _ => (hrow i).2.2.2.2
      _ = (P.map (fun B => deltaP s B % 2)).sum := hfg (fun B => deltaP s B % 2)
      _ ≤ y 1 := odd
  · calc
      (∑ i, ((n - (t i).card) - (c - (t i).sum))) = ∑ i, (weightP 1 (f i) - (c - n)) :=
        sum_congr rfl fun i _ => (hrow i).2.2.2.1
      _ = (P.map (fun B => weightP 1 B - (c - n))).sum := hfg (fun B => weightP 1 B - (c - n))
      _ ≤ y 0 := zeros
  · have h1 := (hrow i).2.2.1
    have h2 := (hrow i).1
    have h3 := (hrow i).2.1
    change c + 2 * (liftTwo (f i)).card ≤ 2 * n + (liftTwo (f i)).sum
    omega

/-- Exact `{0, 1, 2}` completion theorem for `Shift-by-2` (`K = k + 2`, `c ≥ 2 * n`).
Given a legal `Shift-by-2` pool `P` with all `B.sum ≥ s = c - 2 * n`, parity budget `≤ y 1`,
and zero budget `≤ y 0`, produces the exact `m` blocks of size `n` and sum `c` matching `y`. -/
theorem fill_two {k m n c s : ℕ} {P : Pool} (y : ℕ → ℕ)
    (hs : s + 2 * n = c)
    (mass : ∑ v ∈ range (k + 2 + 1), y v = n * m)
    (wt : ∑ v ∈ range (k + 2 + 1), v * y v = c * m)
    (hm : P.card = m) (hsum : P.sum = bandP 2 k y)
    (ok : ∀ B ∈ P, LegalP 2 c B)
    (ge : ∀ B ∈ P, s ≤ B.sum)
    (odd : (P.map (fun B => deltaP s B % 2)).sum ≤ y 1)
    (zeros : (P.map (fun B => weightP 1 B - (c - n))).sum ≤ y 0) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n (k + 2) c (B i)) ∧
      ∑ i, B i = countMultiset (k + 2) y := by
  obtain ⟨t, ht, htsum, htodd, htzero, htcap⟩ :=
    fill_two_tags y hs hm hsum ok ge odd zeros
  let H := liftTwo (bandP 2 k y)
  have hbag : Fill.low (y 0) (y 1) (y 2) + H = countMultiset (k + 2) y :=
    countMultiset_split_two k y
  have hsplit : k + 2 + 1 = 3 + k := by omega
  have hmass' : y 0 + y 1 + y 2 + H.card = n * m := by
    have hlow : (Fill.low (y 0) (y 1) (y 2)).card = y 0 + y 1 + y 2 := by
      simp [Fill.low]
    have htot : (countMultiset (k + 2) y).card = ∑ v ∈ range (k + 2 + 1), y v := by
      let C : Bag →+ ℕ :=
        { toFun := Multiset.card
          map_zero' := by simp
          map_add' := by intros; simp }
      change C (countMultiset (k + 2) y) = _
      rw [countMultiset, map_sum]
      refine sum_congr rfl fun v _ => ?_
      change (Multiset.replicate (y v) v).card = y v
      simp
    have hc := congrArg Multiset.card hbag
    rw [Multiset.card_add, hlow, htot, mass] at hc
    exact hc
  have hwt' : y 1 + 2 * y 2 + H.sum = c * m := by
    have hlow : (Fill.low (y 0) (y 1) (y 2)).sum = y 1 + 2 * y 2 := by
      simp [Fill.low, smul_eq_mul]; ring
    have htot : (countMultiset (k + 2) y).sum = ∑ v ∈ range (k + 2 + 1), v * y v := by
      let S : Bag →+ ℕ :=
        { toFun := Multiset.sum
          map_zero' := by simp
          map_add' := by intros; simp }
      change S (countMultiset (k + 2) y) = _
      rw [countMultiset, map_sum]
      refine sum_congr rfl fun v _ => ?_
      change (Multiset.replicate (y v) v).sum = v * y v
      rw [Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id, mul_comm]
    have hw := congrArg Multiset.sum hbag
    rw [Multiset.sum_add, hlow, htot, wt] at hw
    exact hw
  have hrow_card (i : Fin m) : (t i).card ≤ n := by
    have := htsum i; have := htcap i; omega
  have hrow_cap (i : Fin m) : c - (t i).sum ≤ 2 * (n - (t i).card) := by
    have := htsum i; have := htcap i; omega
  exact Fill.finish t (ht.trans (liftTwo_bandP k y).symm) hbag hrow_card htsum
    hmass' hwt' hrow_cap htzero htodd

/-- Variant of `fill_two` taking the equivalent `y 2` two-budget condition. -/
theorem fill_two_of_two_budget {k m n c s : ℕ} {P : Pool} (y : ℕ → ℕ)
    (hs : s + 2 * n = c)
    (mass : ∑ v ∈ range (k + 2 + 1), y v = n * m)
    (wt : ∑ v ∈ range (k + 2 + 1), v * y v = c * m)
    (hm : P.card = m) (hsum : P.sum = bandP 2 k y)
    (ok : ∀ B ∈ P, LegalP 2 c B)
    (ge : ∀ B ∈ P, s ≤ B.sum)
    (odd : (P.map (fun B => deltaP s B % 2)).sum ≤ y 1)
    (twos : (P.map (fun B => (c - n) - weightP 1 B)).sum ≤ y 2) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n (k + 2) c (B i)) ∧
      ∑ i, B i = countMultiset (k + 2) y := by
  have hmass2 : ∑ v ∈ range (2 + k + 1), y v = n * m := by
    rwa [show 2 + k + 1 = k + 2 + 1 by omega]
  have hwt2 : ∑ v ∈ range (2 + k + 1), v * y v = c * m := by
    rwa [show 2 + k + 1 = k + 2 + 1 by omega]
  have hz := (budget_zero_iff_two y hs hmass2 hwt2 hm hsum).mpr twos
  exact fill_two y hs mass wt hm hsum ok ge odd hz

end ShiftTwo
