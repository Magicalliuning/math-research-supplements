import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Multiset.AddSub
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push

/-!
General `p`-shifted core for Denewade 2.27 under `2K ≤ n` and `c = (p + 1) * n + b`.
Stores each original value `v ∈ {p + 1, …, p + k}` as index `i = v - p ∈ {1, …, k}`,
with `{0, …, p}` implicit.

Proves for ALL `p ≥ 1`:
- the exact moment identities (`momentsP`)
- the paired monotonicity inequality (`paired_nonneg`)
- the average raw-charge lower bound (`raw_avg_p`):
  `(s + c) * m ≤ (bandP p k y).sum + weightP p (bandP p k y)`

Proves for ALL `p ≥ 2`, ALL `2 * (p + k) ≤ n`, ALL `b ≤ n` (`c = (p + 1) * n + b`, `s = n + b`):
- `raw_cap_p`: ZERO tight over-average rows (`A.sum + weightP p A ≤ s + c`).
-/
namespace ShiftTwo
open Finset

abbrev Bag := Multiset ℕ
abbrev Pool := Multiset Bag

/-- Effective weight of a bag of `p`-shifted indices `i = v - p`, i.e., `∑ v`. -/
def weightP (p : ℕ) (B : Bag) : ℕ := B.sum + p * B.card

/-- Unused `{1, …, p}` slack below capacity `c`. -/
def unitsP (p c : ℕ) (B : Bag) : ℕ := c - weightP p B

/-- Excess of index sum above `s = c - p * n` (natural subtraction). -/
def deltaP (s : ℕ) (B : Bag) : ℕ := B.sum - s

/-- Shortfall of index sum below `s` (natural subtraction). -/
def lossP (s : ℕ) (B : Bag) : ℕ := s - B.sum

/-- Total shortfall across a pool. -/
def excessP (s : ℕ) (P : Pool) : ℕ := (P.map (lossP s)).sum

/-- Every stored index is at least `1` (representing an original value `≥ p + 1`). -/
def Pos (B : Bag) : Prop := ∀ x ∈ B, 1 ≤ x

structure LegalP (p c : ℕ) (B : Bag) : Prop where
  pos : Pos B
  cap : weightP p B ≤ c

/-- Removing any single entry drops the index sum strictly below `s`. -/
def Tight (s : ℕ) (A : Bag) : Prop := ∀ a R, A = a ::ₘ R → R.sum < s

structure BestP (p c s : ℕ) (P : Pool) : Prop where
  ok : ∀ B ∈ P, LegalP p c B
  best : ∀ Q : Pool, Q.card = P.card → Q.sum = P.sum →
    (∀ B ∈ Q, LegalP p c B) → excessP s P ≤ excessP s Q

/-- Every stored index in the pool is at most `k`. -/
def Fits (k : ℕ) (P : Pool) : Prop := ∀ i ∈ P.sum, i ≤ k

/-- The multiset of `p`-shifted indices `i = v - p ∈ {1, …, k}` from count vector `y`. -/
def bandP (p k : ℕ) (y : ℕ → ℕ) : Bag :=
  ∑ i ∈ range k, Multiset.replicate (y (p + 1 + i)) (i + 1)

section Basic
variable {p c s k : ℕ} {A B : Bag} {P : Pool}

@[simp] lemma weightP_zero (p : ℕ) : weightP p 0 = 0 := by simp [weightP]

lemma weightP_add (p : ℕ) (A B : Bag) :
    weightP p (A + B) = weightP p A + weightP p B := by
  simp only [weightP, Multiset.sum_add, Multiset.card_add]
  ring

lemma weightP_cons (p x : ℕ) (B : Bag) :
    weightP p (x ::ₘ B) = weightP p B + x + p := by
  simp only [weightP, Multiset.sum_cons, Multiset.card_cons]
  ring

lemma weightP_sum (p : ℕ) (P : Pool) :
    weightP p P.sum = (P.map (weightP p)).sum := by
  induction P using Multiset.induction_on with
  | empty => simp [weightP]
  | cons X P ih =>
    rw [Multiset.sum_cons, weightP_add, Multiset.map_cons, Multiset.sum_cons, ih]

lemma excessP_cons (s : ℕ) (X : Bag) (P : Pool) :
    excessP s (X ::ₘ P) = lossP s X + excessP s P := by
  simp [excessP]

lemma pos_add : Pos (A + B) ↔ Pos A ∧ Pos B := by
  simp [Pos, Multiset.mem_add, or_imp, forall_and]

lemma pos_cons {x : ℕ} : Pos (x ::ₘ B) ↔ 1 ≤ x ∧ Pos B := by
  simp [Pos, Multiset.mem_cons, or_imp, forall_and]

lemma Pos.le (h : Pos B) : B.card ≤ B.sum := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons x B ih =>
    obtain ⟨hx, hB⟩ := pos_cons.mp h
    have := ih hB
    rw [Multiset.card_cons, Multiset.sum_cons]
    omega

lemma card_cost {a : ℕ} (h : ∀ x ∈ B, a ≤ x) : a * B.card ≤ B.sum := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons x B ih =>
    have hx := h x (by simp)
    have hB := ih (fun y hy => h y (by simp [hy]))
    rw [Multiset.card_cons, Multiset.sum_cons, Nat.mul_succ]
    omega

lemma min_item (h : 1 ≤ B.card) : ∃ a R, B = a ::ₘ R ∧ ∀ x ∈ B, a ≤ x := by
  induction B using Multiset.induction_on with
  | empty => simp at h
  | cons x B ih =>
    by_cases z : B.card = 0
    · rw [Multiset.card_eq_zero.mp z]
      exact ⟨x, 0, rfl, by simp⟩
    · obtain ⟨a, R, e, lo⟩ := ih (by omega)
      by_cases xa : x ≤ a
      · refine ⟨x, B, rfl, ?_⟩
        intro y hy
        rcases Multiset.mem_cons.mp hy with rfl | hy
        · exact le_rfl
        · exact xa.trans (lo y hy)
      · refine ⟨a, x ::ₘ R, by rw [e, Multiset.cons_swap], ?_⟩
        intro y hy
        rcases Multiset.mem_cons.mp hy with rfl | hy
        · omega
        · exact lo y hy

lemma inside (w : Fits k P) (ha : A ∈ P) (i : ℕ) (hi : i ∈ A) : i ≤ k := by
  obtain ⟨X, e⟩ := Multiset.exists_cons_of_mem ha
  exact w i (by rw [e, Multiset.sum_cons]; simp [hi])

lemma minimizeP (s : ℕ) (P : Pool) (ok : ∀ B ∈ P, LegalP p c B) :
    ∃ Q : Pool, Q.card = P.card ∧ Q.sum = P.sum ∧ BestP p c s Q := by
  classical
  let H (r : ℕ) := ∃ Q : Pool, Q.card = P.card ∧ Q.sum = P.sum ∧
    (∀ B ∈ Q, LegalP p c B) ∧ excessP s Q = r
  have ex : ∃ r, H r := ⟨_, P, rfl, rfl, ok, rfl⟩
  obtain ⟨Q, hq, eq, oq, cq⟩ := Nat.find_spec ex
  refine ⟨Q, hq, eq, oq, ?_⟩
  intro R cr er hr
  rw [cq]
  exact Nat.find_min' ex ⟨R, cr.trans hq, er.trans eq, hr, rfl⟩

lemma total_unitsP (ok : ∀ B ∈ P, LegalP p c B) :
    (P.map (unitsP p c)).sum + weightP p P.sum = c * P.card := by
  induction P using Multiset.induction_on with
  | empty => simp [weightP]
  | cons X P ih =>
    have le := (ok X (by simp)).cap
    have l := ih (fun Y hy => ok Y (by simp [hy]))
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, weightP_add,
      Multiset.card_cons, Nat.mul_succ]
    unfold unitsP at l ⊢
    omega

lemma count_bandP (v p k : ℕ) (pv : 1 ≤ v) (y : ℕ → ℕ) :
    Multiset.count v (bandP p k y) = if v ≤ k then y (p + v) else 0 := by
  let L : Bag →+ ℕ :=
    { toFun := Multiset.count v
      map_zero' := by simp
      map_add' := by intros; simp }
  have rep (i : ℕ) : L (Multiset.replicate (y (p + 1 + i)) (i + 1)) =
      if i + 1 = v then y (p + 1 + i) else 0 := Multiset.count_replicate v (i + 1) _
  have e (i : ℕ) : i + 1 = v ↔ i = v - 1 := by omega
  change L (bandP p k y) = _
  simp only [bandP, map_sum, rep, e, sum_ite_eq', mem_range]
  have hadd : p + 1 + (v - 1) = p + v := by omega
  rw [hadd]
  split_ifs <;> first | rfl | omega

lemma fits_bandP (p k : ℕ) (y : ℕ → ℕ) (hsum : P.sum = bandP p k y) : Fits k P := by
  intro i hi
  by_cases pi : 1 ≤ i
  · have hc := Multiset.count_pos.mpr hi
    rw [hsum, count_bandP i p k pi] at hc
    split_ifs at hc with h
    · exact h
    · omega
  · omega

lemma card_bandP (p k : ℕ) (y : ℕ → ℕ) :
    (bandP p k y).card = ∑ i ∈ range k, y (p + 1 + i) := by
  let C : Bag →+ ℕ :=
    { toFun := Multiset.card
      map_zero' := by simp
      map_add' := by intros; simp }
  change C (bandP p k y) = _
  rw [bandP, map_sum]
  refine sum_congr rfl fun i _ => ?_
  change (Multiset.replicate (y (p + 1 + i)) (i + 1)).card = y (p + 1 + i)
  simp

lemma sum_bandP (p k : ℕ) (y : ℕ → ℕ) :
    (bandP p k y).sum = ∑ i ∈ range k, (i + 1) * y (p + 1 + i) := by
  let S : Bag →+ ℕ :=
    { toFun := Multiset.sum
      map_zero' := by simp
      map_add' := by intros; simp }
  change S (bandP p k y) = _
  rw [bandP, map_sum]
  refine sum_congr rfl fun i _ => ?_
  change (Multiset.replicate (y (p + 1 + i)) (i + 1)).sum = (i + 1) * y (p + 1 + i)
  rw [Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id, mul_comm]

end Basic

section Moments

/-- Exact moment identities for the `p`-shifted representation with `K = p + k`. -/
lemma momentsP {p k m n c s : ℕ} (y : ℕ → ℕ)
    (hs : s + p * n = c)
    (mass : ∑ v ∈ range (p + k + 1), y v = n * m)
    (wt : ∑ v ∈ range (p + k + 1), v * y v = c * m) :
    (bandP p k y).sum = s * m + ∑ v ∈ range (p + 1), (p - v) * y v ∧
    (bandP p k y).card + ∑ v ∈ range (p + 1), y v = n * m ∧
    weightP p (bandP p k y) + ∑ v ∈ range (p + 1), v * y v = c * m := by
  have hsplit : p + k + 1 = (p + 1) + k := by omega
  rw [hsplit, sum_range_add] at mass wt
  have hcard : (bandP p k y).card + ∑ v ∈ range (p + 1), y v = n * m := by
    rw [card_bandP, add_comm]
    exact mass
  have htail : (∑ i ∈ range k, (p + 1 + i) * y (p + 1 + i)) =
      (bandP p k y).sum + p * (bandP p k y).card := by
    rw [sum_bandP, card_bandP, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  have hweight : weightP p (bandP p k y) + ∑ v ∈ range (p + 1), v * y v = c * m := by
    unfold weightP
    rw [← htail, add_comm]
    exact wt
  have hlow : (∑ v ∈ range (p + 1), (p - v) * y v) + (∑ v ∈ range (p + 1), v * y v) =
      p * ∑ v ∈ range (p + 1), y v := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun v hv => ?_
    have hv' : v ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hv)
    rw [← Nat.add_mul, Nat.sub_add_cancel hv']
  have hcm : s * m + p * (n * m) = c * m := by
    rw [← hs, Nat.add_mul]
    ring
  have hsum : (bandP p k y).sum = s * m + ∑ v ∈ range (p + 1), (p - v) * y v := by
    unfold weightP at hweight
    have hpn := congrArg (p * ·) hcard
    rw [Nat.mul_add] at hpn
    omega
  exact ⟨hsum, hcard, hweight⟩

/-- Pairing `v` with `p - v` yields `∑_{v=0}^p v y_v ≤ ∑_{v=0}^p (p - v) y_v`
for any nonincreasing `y` on `0, …, p`. -/
lemma paired_nonneg (p : ℕ) (y : ℕ → ℕ) (hy : ∀ v < p, y (v + 1) ≤ y v) :
    (∑ v ∈ range (p + 1), v * y v) ≤ ∑ v ∈ range (p + 1), (p - v) * y v := by
  have down (i j : ℕ) (ij : i ≤ j) (jp : j ≤ p) : y j ≤ y i := by
    induction j, ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (hy j (by omega)).trans (ih (by omega))
  have pair (v : ℕ) (vp : v ≤ p) :
      v * y v + (p - v) * y (p - v) ≤ (p - v) * y v + v * y (p - v) := by
    rcases le_total v (p - v) with h | h
    · have hdw := down v (p - v) h (by omega)
      have hmul := Nat.mul_le_mul_left (p - v - v) hdw
      have e1 : v + (p - v - v) = p - v := by omega
      nlinarith only [hmul, congrArg (· * y v) e1, congrArg (· * y (p - v)) e1]
    · have hdw := down (p - v) v h (by omega)
      have hmul := Nat.mul_le_mul_left (v - (p - v)) hdw
      have e1 : (p - v) + (v - (p - v)) = v := by omega
      nlinarith only [hmul, congrArg (· * y v) e1, congrArg (· * y (p - v)) e1]
  have h2 : (∑ v ∈ range (p + 1), v * y v) + (∑ v ∈ range (p + 1), v * y v) ≤
      (∑ v ∈ range (p + 1), (p - v) * y v) + (∑ v ∈ range (p + 1), (p - v) * y v) := by
    have hr1 : (∑ v ∈ range (p + 1), v * y v) =
        ∑ v ∈ range (p + 1), (p - v) * y (p - v) := by
      rw [← sum_range_reflect (fun v => v * y v) (p + 1)]
      exact sum_congr rfl fun v _ => by simp
    have hr2 : (∑ v ∈ range (p + 1), (p - v) * y v) =
        ∑ v ∈ range (p + 1), v * y (p - v) := by
      rw [← sum_range_reflect (fun v => (p - v) * y v) (p + 1)]
      exact sum_congr rfl fun v hv => by
        have hv' : v ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hv)
        have hsub : p + 1 - 1 - v = p - v := by omega
        rw [hsub, show p - (p - v) = v by omega]
    conv_lhs => rhs; rw [hr1]
    conv_rhs => rhs; rw [hr2]
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun v hv => pair v (Nat.lt_succ_iff.mp (mem_range.mp hv))
  omega

/-- Average raw-charge lower bound for ALL `p ≥ 1`:
`(s + c) * m ≤ (bandP p k y).sum + weightP p (bandP p k y)`. -/
theorem raw_avg_p {p k m n c s : ℕ} (y : ℕ → ℕ)
    (hy : ∀ v < p, y (v + 1) ≤ y v)
    (hs : s + p * n = c)
    (mass : ∑ v ∈ range (p + k + 1), y v = n * m)
    (wt : ∑ v ∈ range (p + k + 1), v * y v = c * m) :
    (s + c) * m ≤ (bandP p k y).sum + weightP p (bandP p k y) := by
  obtain ⟨hsum, _, hweight⟩ := momentsP y hs mass wt
  have hpair := paired_nonneg p y hy
  rw [Nat.add_mul]
  omega

/-- At `p = 2`, the `y 1` term cancels identically:
`(bandP 2 k y).sum + weightP 2 (bandP 2 k y) = (s + c) * m + 2 * (y 0 - y 2)`. -/
lemma raw_avg_two_eq {k m n c s : ℕ} (y : ℕ → ℕ)
    (h01 : y 1 ≤ y 0) (h12 : y 2 ≤ y 1)
    (hs : s + 2 * n = c)
    (mass : ∑ v ∈ range (2 + k + 1), y v = n * m)
    (wt : ∑ v ∈ range (2 + k + 1), v * y v = c * m) :
    (bandP 2 k y).sum + weightP 2 (bandP 2 k y) = (s + c) * m + 2 * (y 0 - y 2) := by
  obtain ⟨hsum, _, hweight⟩ := momentsP (p := 2) y hs mass wt
  simp only [sum_range_succ, sum_range_zero, zero_add] at hsum hweight
  rw [Nat.add_mul]
  omega

/-- If a pool meets the average lower bound and contains a shortfall row `B.sum < s`,
then it contains a strictly over-average row `s + c < A.sum + weightP p A`. -/
lemma average_rawP {p c s : ℕ} {P : Pool} {B : Bag}
    (avg : (s + c) * P.card ≤ P.sum.sum + weightP p P.sum)
    (hb : B ∈ P) (legB : LegalP p c B) (bad : B.sum < s) :
    ∃ A ∈ P, s + c < A.sum + weightP p A := by
  by_contra! no
  have all (X : Pool) (inc : ∀ D ∈ X, D ∈ P) :
      X.sum.sum + weightP p X.sum ≤ (s + c) * X.card := by
    induction X using Multiset.induction_on with
    | empty => simp
    | cons A X ih =>
      have hA := no A (inc _ (by simp))
      have hX := ih (fun Y hy => inc Y (by simp [hy]))
      rw [Multiset.sum_cons, Multiset.sum_add, weightP_add, Multiset.card_cons, Nat.mul_succ]
      omega
  obtain ⟨X, e⟩ := Multiset.exists_cons_of_mem hb
  have hX := all X (fun Y hy => by rw [e]; simp [hy])
  have hcap := legB.cap
  rw [e, Multiset.sum_cons, Multiset.sum_add, weightP_add, Multiset.card_cons, Nat.mul_succ] at avg
  omega

end Moments

section RawCap

/-- Key `Shift-by-p` structural theorem: for ALL `p ≥ 2`, ALL `2 * (p + k) ≤ n`,
and ALL `c = (p + 1) * n + b` with `b ≤ n` (`s = n + b`), NO tight legal row exceeds
the raw average `s + c`. Zero boundary exceptions! -/
theorem raw_cap_p {p n k b c s : ℕ} {A : Bag}
    (hp : 2 ≤ p) (hb : b ≤ n)
    (hc : c = (p + 1) * n + b) (hs : s = n + b)
    (hK : 2 * (p + k) ≤ n)
    (pos : Pos A) (cap : weightP p A ≤ c) (tight : Tight s A)
    (width : ∀ i ∈ A, i ≤ k) :
    A.sum + weightP p A ≤ s + c := by
  by_contra! over
  unfold weightP at cap over
  have hc_sp : c = s + p * n := by rw [hc, hs]; ring
  have hδ_gt : c - (A.sum + p * A.card) < A.sum - s := by omega
  let δ := A.sum - s
  let u := c - (A.sum + p * A.card)
  have hδ_pos : 1 ≤ δ := by omega
  have hsum_A : A.sum = s + δ := by omega
  have hcard_le : A.card ≤ n := by
    have : p * A.card ≤ p * n := by omega
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hbal : p * (n - A.card) = δ + u := by
    rw [Nat.mul_sub_left_distrib]
    omega
  have hne : 1 ≤ A.card := by
    by_contra! z
    have h0 : A = 0 := Multiset.card_eq_zero.mp (by omega)
    rw [h0] at hsum_A
    simp at hsum_A
    omega
  obtain ⟨a, R, e, lo⟩ := min_item hne
  have ha_mem : a ∈ A := by rw [e]; simp
  have ha_pos : 1 ≤ a := pos a ha_mem
  have ha_le : a ≤ k := width a ha_mem
  have hR_lt : R.sum < s := tight a R e
  have hR_sum : A.sum = a + R.sum := by rw [e, Multiset.sum_cons]
  have hR_card : A.card = R.card + 1 := by rw [e, Multiset.card_cons]
  have hδ_le : δ ≤ a - 1 := by omega
  by_cases ha1 : a = 1
  · omega
  by_cases ha2 : a = 2
  · have h1 : p * (n - A.card) = 1 := by omega
    rcases Nat.eq_zero_or_pos (n - A.card) with hz | hpos
    · rw [hz, mul_zero] at h1; omega
    · have : p * 1 ≤ p * (n - A.card) := Nat.mul_le_mul_left p hpos
      omega
  have ha3 : 3 ≤ a := by omega
  have hbal_le : 2 * (n - A.card) ≤ 2 * a - 3 := by
    have h2p : 2 * (n - A.card) ≤ p * (n - A.card) := Nat.mul_le_mul_right _ hp
    omega
  have hna_le : n - A.card ≤ a - 2 := by omega
  have hR_ge : n + 1 - a ≤ R.card := by omega
  have hR_lb : a * R.card ≤ R.sum :=
    card_cost (fun x hx => lo x (by rw [e]; simp [hx]))
  have hmul : a * (n + 1 - a) ≤ a * R.card := Nat.mul_le_mul_left a hR_ge
  let q := n + 1 - a
  have hq_ge : a + 5 ≤ q := by dsimp [q]; omega
  have hn_eq : 2 * n + 2 = 2 * a + 2 * q := by dsimp [q]; omega
  have hquad : 2 * n ≤ a * q := by
    have ha_e : (a - 3) + 3 = a := by omega
    have hq_e : (q - 8) + 8 = q := by omega
    have hmul_e : a * q = ((a - 3) + 3) * ((q - 8) + 8) := by rw [ha_e, hq_e]
    have hprod : ((a - 3) + 3) * ((q - 8) + 8) =
        (a - 3) * (q - 8) + 8 * (a - 3) + 3 * (q - 8) + 24 := by ring
    omega
  have hs_le : s ≤ 2 * n := by omega
  change a * q ≤ a * R.card at hmul
  omega

/-- Equivalent units form of `raw_cap_p`: `A.sum ≤ s + unitsP p c A`. -/
theorem raw_cap_p_units {p n k b c s : ℕ} {A : Bag}
    (hp : 2 ≤ p) (hb : b ≤ n)
    (hc : c = (p + 1) * n + b) (hs : s = n + b)
    (hK : 2 * (p + k) ≤ n)
    (pos : Pos A) (cap : weightP p A ≤ c) (tight : Tight s A)
    (width : ∀ i ∈ A, i ≤ k) :
    A.sum ≤ s + unitsP p c A := by
  have h := raw_cap_p hp hb hc hs hK pos cap tight width
  unfold unitsP
  omega

/-- In any pool meeting the raw average bound with `Fits k P`, `2 * (p + k) ≤ n`,
`p ≥ 2`, `c = (p + 1) * n + b`, `b ≤ n`, `s = n + b`, a shortfall row `B.sum < s`
forces some non-tight row `A ∈ P`. -/
theorem exists_nontight_p {p n k b c s : ℕ} {P : Pool} {B : Bag}
    (hp : 2 ≤ p) (hb : b ≤ n)
    (hc : c = (p + 1) * n + b) (hs : s = n + b)
    (hK : 2 * (p + k) ≤ n)
    (ok : ∀ X ∈ P, LegalP p c X) (width : Fits k P)
    (avg : (s + c) * P.card ≤ P.sum.sum + weightP p P.sum)
    (hb_mem : B ∈ P) (bad : B.sum < s) :
    ∃ A ∈ P, ¬ Tight s A := by
  obtain ⟨A, hA, over⟩ := average_rawP avg hb_mem (ok B hb_mem) bad
  refine ⟨A, hA, fun t => ?_⟩
  have hle := raw_cap_p hp hb hc hs hK (ok A hA).pos (ok A hA).cap t (inside width hA)
  omega

end RawCap

end ShiftTwo
