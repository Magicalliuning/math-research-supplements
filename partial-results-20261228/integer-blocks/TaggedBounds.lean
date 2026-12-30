import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Algebra.Order.Ring.Int

/-!
Necessary conditions for integer equal-load blocks from a non-increasing inventory.
The tag and static cutoff argument follows @EugeneDraitsev (#3266757).
The reachability analysis uses the first-entry observation of @Alex-Bouchet (#3265711).
Both were publicly discussed at https://lefttosolve.com/p/finance-monotone-count-vector-blocks .
The simultaneous exchange argument uses the entire collection of rows containing a given
missing value. This file only establishes the necessary conditions and their stated consequences.
The Lean implementation and proofs were produced with OpenAI Codex.
Statement and definitions adapted from @SkylerIreland's OMA problem at
https://github.com/lefttosolve2/open-math-agents/blob/7706a5d30fbd49f0dcec31fef3c0e24f9e03cc71/statements/finance-monotone-count-vector-blocks.lean .
No proof of that statement is imported.
-/

open Finset

namespace OMA.S_finance_monotone_count_vector_blocks

def countMultiset (K : ℕ) (y : ℕ → ℕ) : Multiset ℕ :=
  ∑ v ∈ Finset.range (K + 1), Multiset.replicate (y v) v

def IsBlock (n K c : ℕ) (B : Multiset ℕ) : Prop :=
  Multiset.card B = n ∧ (∀ x ∈ B, x ≤ K) ∧ B.sum = c

def BlockQuestion : Prop :=
  ∀ n K m c : ℕ, 2 ≤ n → 1 ≤ K → 1 ≤ m → K ≤ c →
    ∀ y : ℕ → ℕ, (∀ v, v < K → y (v + 1) ≤ y v) →
      ∑ v ∈ Finset.range (K + 1), y v = n * m →
      ∑ v ∈ Finset.range (K + 1), v * y v = c * m →
      ∃ blocks : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (blocks i)) ∧
        ∑ i, blocks i = countMultiset K y

namespace Tagged

variable {k m K c : ℕ}

structure Table (k m : ℕ) where
  low : Fin m → Fin k → ℕ
  tag : Fin m → ℕ

def load (x : Table k m) (i : Fin m) : ℕ := x.tag i + ∑ j, x.low i j

def bag (x : Table k m) (i : Fin m) : Multiset ℕ :=
  {x.tag i} + ∑ j, {x.low i j}

def inventory (x : Table k m) : Multiset ℕ := ∑ i, bag x i

theorem total (x : Table k m) : (inventory x).sum = ∑ i, load x i := by
  simp [inventory, bag, load, Multiset.sum_sum]

theorem cardBag (x : Table k m) (i : Fin m) : (bag x i).card = k+1 := by
  simp [bag, Multiset.card_sum]

theorem entryBound {y : ℕ → ℕ} {a : ℕ} (ha : a ∈ countMultiset K y) :
    a ≤ K := by
  simp [countMultiset, Multiset.mem_sum] at ha
  obtain ⟨j,hj,h⟩ := ha
  have : a = j := (Multiset.mem_replicate.mp h).2
  omega

theorem blocks {x : Table k m} {y : ℕ → ℕ}
    (hy : inventory x = countMultiset K y) (h : ∀ i, load x i = c) :
    ∃ blocks : Fin m → Multiset ℕ, (∀ i, IsBlock (k+1) K c (blocks i)) ∧
      ∑ i, blocks i = countMultiset K y := by
  refine ⟨bag x, fun i => ⟨cardBag x i, ?_, ?_⟩,hy⟩
  · intro a ha
    apply entryBound (y := y)
    rw [← hy]
    exact Multiset.mem_sum.mpr ⟨i,mem_univ i,ha⟩
  · simpa [bag, load, Multiset.sum_sum] using h i


theorem inventory_card (y : ℕ → ℕ) :
    (countMultiset K y).card = ∑ v ∈ range (K+1), y v := by
  simp [countMultiset, Multiset.card_sum]

theorem inventory_sum (y : ℕ → ℕ) :
    (countMultiset K y).sum = ∑ v ∈ range (K+1), v * y v := by
  simp [countMultiset, Multiset.sum_sum, mul_comm]

theorem inventory_count (y : ℕ → ℕ) {v : ℕ} (hv : v ≤ K) :
    Multiset.count v (countMultiset K y) = y v := by
  simp [countMultiset, Multiset.count_sum', Multiset.count_replicate, hv]

theorem loads_total {x : Table k m} {y : ℕ → ℕ}
    (hy : inventory x = countMultiset K y)
    (hs : ∑ v ∈ range (K+1), v * y v = c * m) :
    ∑ i, load x i = c * m := by
  rw [← total,hy,inventory_sum,hs]

theorem flat_of_small_spread {x : Table k m} {y : ℕ → ℕ}
    (hy : inventory x = countMultiset K y)
    (hs : ∑ v ∈ range (K+1), v * y v = c * m)
    (h : ∀ i j, load x i ≤ load x j + 1) : ∀ i, load x i = c := by
  have ht := loads_total hy hs
  have hc : ∑ _i : Fin m, c = c * m := by simp [mul_comm]
  intro i
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl|hg
  · have he : ∑ j, load x j < ∑ _j : Fin m, c :=
      sum_lt_sum (fun j _ => by have := h j i; omega) ⟨i,mem_univ i,hl⟩
    omega
  · have he : ∑ _j : Fin m, c < ∑ j, load x j :=
      sum_lt_sum (fun j _ => by have := h i j; omega) ⟨i,mem_univ i,hg⟩
    omega


def Ordered (x : Table k m) : Prop := ∀ i j r, x.low i r ≤ x.tag j

private theorem list_inventory (l : List ℕ) :
    (∑ i : Fin l.length, ({l.get i} : Multiset ℕ)) = (l : Multiset ℕ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, List.get_cons_zero]
    change ({a} : Multiset ℕ) + ∑ i : Fin l.length, ({l.get i} : Multiset ℕ) = _
    rw [ih]
    simp

theorem initial {y : ℕ → ℕ} (hmass : ∑ v ∈ range (K+1), y v = (k+1)*m) :
    ∃ x : Table k m, inventory x = countMultiset K y ∧ Ordered x := by
  let S := countMultiset K y
  let L := S.sort (· ≤ ·)
  have hlen : k*m + m = L.length := by
    dsimp [L,S]
    rw [Multiset.length_sort,inventory_card,hmass,add_mul,one_mul]
  let e : ((Fin k × Fin m) ⊕ Fin m) ≃ Fin L.length :=
    ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv).trans
      (finCongr hlen)
  let x : Table k m := ⟨fun i j => L.get (e (.inl (j,i))), fun i => L.get (e (.inr i))⟩
  refine ⟨x, ?_, ?_⟩
  · have hx := e.sum_comp (fun t => ({L.get t} : Multiset ℕ))
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, list_inventory, sum_comm] at hx
    unfold inventory bag
    rw [sum_add_distrib, add_comm]
    refine hx.trans ?_
    exact Multiset.sort_eq _ _
  · have hp : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
    intro i j r
    change L.get (e (.inl (r,i))) ≤ L.get (e (.inr j))
    apply List.pairwise_iff_get.mp hp
    change (finProdFinEquiv (r,i)).val < k*m+j.val
    exact lt_of_lt_of_le (finProdFinEquiv (r,i)).isLt (Nat.le_add_right _ _)

def energy (x : Table k m) : ℕ := ∑ i, (load x i)^2

theorem minimal {y : ℕ → ℕ} (hmass : ∑ v ∈ range (K+1), y v = (k+1)*m) :
    ∃ x : Table k m, (inventory x = countMultiset K y ∧ Ordered x) ∧
      ∀ z : Table k m, inventory z = countMultiset K y → Ordered z → energy x ≤ energy z := by
  classical
  let P : ℕ → Prop := fun d => ∃ x : Table k m,
    (inventory x = countMultiset K y ∧ Ordered x) ∧ energy x = d
  obtain ⟨i, hi⟩ := initial hmass
  have hp : ∃ d, P d := ⟨energy i, i, hi, rfl⟩
  obtain ⟨x,hx,hd⟩ := Nat.find_spec hp
  refine ⟨x,hx,fun z hz ho => ?_⟩
  rw [hd]
  exact Nat.find_min' hp ⟨z,⟨hz,ho⟩,rfl⟩


/-- The reflection inequality on one integer interval. -/
def intervalPrice (lo hi v : ℕ) : ℤ :=
  if lo ≤ v ∧ v ≤ hi then 2*(v : ℤ) - lo - hi else 0

private theorem noninc {y : ℕ → ℕ} (hy : ∀ v, v < K → y (v+1) ≤ y v)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ K) : y b ≤ y a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact (hy b (by omega)).trans (ih (by omega))

theorem price_nonpos {lo hi : ℕ} {y : ℕ → ℕ}
    (hy : ∀ v, v < K → y (v+1) ≤ y v) (hl : lo ≤ hi) (hh : hi ≤ K) :
    ∑ v ∈ range (K+1), (y v : ℤ) * intervalPrice lo hi v ≤ 0 := by
  let w : ℕ → ℤ := fun v => y v * intervalPrice lo hi v
  have hs : ∑ v ∈ range (K+1), w v = ∑ v ∈ Ico lo (hi+1), w v := by
    symm
    refine sum_subset (fun i hi' => mem_range.mpr (by obtain ⟨_,_⟩ := mem_Ico.mp hi'; omega)) ?_
    intro i _ hn
    simp only [mem_Ico] at hn
    simp [w, intervalPrice, show ¬ (lo ≤ i ∧ i ≤ hi) by omega]
  change ∑ v ∈ range (K+1), w v ≤ 0
  rw [hs, sum_Ico_eq_sum_range]
  let s := hi+1-lo
  let W := fun i => w (lo+i)
  have hp : ∀ i ∈ range s, W i + W (s-1-i) ≤ 0 := by
    intro i hi'
    have h : i < s := mem_range.mp hi'
    have e : lo+(s-1-i)+(lo+i)=lo+hi := by unfold s at *; omega
    have h1 : lo+i ≤ hi := by omega
    have h2 : lo+(s-1-i) ≤ hi := by omega
    have ei : (2 : ℤ) * ↑(lo+(s-1-i)) - lo - hi =
        -(2 * ↑(lo+i) - lo - hi) := by omega
    dsimp only [W,w,intervalPrice]
    rw [if_pos ⟨Nat.le_add_right _ _,h1⟩,if_pos ⟨Nat.le_add_right _ _,h2⟩,ei,
      mul_neg,← sub_eq_add_neg, ← sub_mul]
    by_cases hle : lo+i ≤ lo+(s-1-i)
    · have ha := noninc hy hle (h2.trans hh)
      exact mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    · have ha := noninc hy (le_of_not_ge hle) (h1.trans hh)
      exact mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
  have hp' := Finset.sum_nonpos hp
  rw [sum_add_distrib, sum_range_reflect] at hp'
  change (∑ i ∈ range s, W i) ≤ 0
  omega

def score (p : ℕ → ℤ) : Multiset ℕ →+ ℤ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom p)

theorem score_single (p : ℕ → ℤ) (v : ℕ) : score p {v} = p v := by
  simp [score]

theorem sum_score (p : ℕ → ℤ) (x : Table k m) :
    score p (inventory x) = ∑ i, (p (x.tag i) + ∑ j, p (x.low i j)) := by
  simp only [inventory, bag, map_sum, map_add, score_single]

theorem profile_score (p : ℕ → ℤ) (y : ℕ → ℕ) :
    score p (countMultiset K y) = ∑ v ∈ range (K+1), (y v : ℤ) * p v := by
  unfold countMultiset
  rw [map_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [← Multiset.nsmul_singleton, map_nsmul, score_single, nsmul_eq_mul]


/-- A cutoff separates all rows containing a small low position from large lows.
The two-interval argument is due to @EugeneDraitsev (Left to Solve #3266757). -/
structure Cut (x : Table k m) (C H : ℕ) : Prop where
  tag : ∀ i, H ≤ x.tag i
  heavy : ∀ i, C < load x i → ∀ j, x.low i j ≤ H
  small : ∀ i, (∃ j, x.low i j < H) → C ≤ load x i ∧ ∀ j, x.low i j ≤ H

private theorem addBound {x : Table k m} {C H : ℕ} (a : Cut x C H)
    {i : Fin m} (h1 : C ≤ x.tag i + k*H) :
    C ≤ load x i ∧ ∀ j, x.low i j ≤ H := by
  by_cases h : ∃ j, x.low i j < H
  · exact a.small i h
  have h' : ∀ j, H ≤ x.low i j := by simpa only [not_exists, not_lt] using h
  have hle : k*H ≤ ∑ j, x.low i j := by
    simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using
      (sum_le_sum (s := (univ : Finset (Fin k))) (f := fun _ => H)
        (g := x.low i) fun j _ => h' j)
  have h2 : C ≤ load x i := by unfold load; omega
  refine ⟨h2,fun j => ?_⟩
  by_contra hin
  have hstrict : k * H < ∑ t, x.low i t := by
    simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using
      (sum_lt_sum (s := (univ : Finset (Fin k))) (f := fun _ => H)
        (g := x.low i) (fun t _ => h' t) ⟨j,mem_univ _,lt_of_not_ge hin⟩)
  exact hin (a.heavy i (by unfold load; omega) j)

private theorem entryTag {x : Table k m} {y : ℕ → ℕ}
    (hY : inventory x = countMultiset K y) (i : Fin m) : x.tag i ≤ K := by
  apply entryBound (y := y)
  rw [← hY]
  exact Multiset.mem_sum.mpr ⟨i, mem_univ _, by simp [bag]⟩

theorem noCut {x : Table k m} {y : ℕ → ℕ} {C H : ℕ}
    (hY : inventory x = countMultiset K y) (ho : Ordered x)
    (hy : ∀ v, v < K → y (v+1) ≤ y v) (hC : K ≤ C)
    (tooBig : ∃ i, C < load x i) (tooSmall : ∃ i, load x i < C) :
    ¬ Cut x C H := by
  intro a
  obtain ⟨i,hi⟩ := tooBig
  obtain ⟨u,hu⟩ := tooSmall
  have hsum (r : Fin m) (h : ∀ j, x.low r j ≤ H) : load x r ≤ x.tag r + k*H := by
    unfold load
    apply Nat.add_le_add_left
    simpa using (sum_le_sum (s := (univ : Finset (Fin k))) (f := x.low r)
      (g := fun _ => H) fun j _ => h j)
  have hleft : x.tag u+k*H < C :=
    lt_of_not_ge fun h => (not_le.mpr hu) (addBound a h).1
  let q := C-k*H
  have hq : H < q := by have := a.tag u; unfold q; omega
  have hcq : q+k*H=C := by unfold q; omega
  have htop := hsum i (a.heavy i hi)
  have htag := entryTag hY i
  have hqK : q ≤ K := by omega
  let p := fun v => intervalPrice 0 H v + intervalPrice q K v
  have hnon : score p (inventory x) ≤ 0 := by
    rw [hY, profile_score]
    simp only [p, mul_add, sum_add_distrib]
    exact add_nonpos (price_nonpos hy (Nat.zero_le H) (by omega))
      (price_nonpos hy hqK (le_refl K))
  have lowP (v : ℕ) (hv : v ≤ H) : p v = 2*(v:ℤ)-H := by
    dsimp [p,intervalPrice]
    split_ifs <;> omega
  have highP (v : ℕ) (hv : H ≤ v) (hv' : v < q) : 0 ≤ p v := by
    dsimp [p,intervalPrice]
    split_ifs <;> omega
  have good (r : Fin m) (ht : q ≤ x.tag r) :
      p (x.tag r) + (∑ j, p (x.low r j)) =
      2*(load x r : ℤ) - C - K := by
    obtain ⟨_,h⟩ := addBound a (i := r) (by omega)
    have htag' : p (x.tag r) = 2*(x.tag r : ℤ) - q - K := by
      have := entryTag hY r
      dsimp [p,intervalPrice]
      split_ifs <;> omega
    rw [htag', sum_congr rfl (fun j _ => lowP _ (h j)),sum_sub_distrib,
      ← Finset.mul_sum, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    simp only [load, Nat.cast_add,Nat.cast_sum]
    omega
  have one (r : Fin m) : 0 ≤ p (x.tag r) + ∑ j, p (x.low r j) := by
    by_cases ht : q ≤ x.tag r
    · have hl := (addBound a (i := r) (by omega)).1
      rw [good r ht]
      omega
    · have h : ∀ j, H ≤ x.low r j := by
        intro j
        by_contra! hj
        obtain ⟨h1,h2⟩ := a.small r ⟨j,hj⟩
        have := hsum r h2
        omega
      refine add_nonneg (highP _ (a.tag r) (by omega)) (sum_nonneg fun j _ => ?_)
      exact highP _ (h j) (lt_of_le_of_lt (ho r r j) (lt_of_not_ge ht))
  have pos : 0 < p (x.tag i) + ∑ j, p (x.low i j) := by
    rw [good i (by omega)]
    omega
  rw [sum_score] at hnon
  exact (not_lt.mpr hnon) (sum_pos' (fun r _ => one r) ⟨i,mem_univ i,pos⟩)


def Best (x : Table k m) : Prop :=
  ∀ z : Table k m, inventory z = inventory x → Ordered z → energy x ≤ energy z

def Height (x : Table k m) (C : ℕ) : Prop :=
  (∀ i, load x i ≤ C+1) ∧ ∃ i, load x i = C+1

theorem strict_or_flat {x : Table k m} {y : ℕ → ℕ}
    (hY : inventory x = countMultiset K y)
    (hs : ∑ v ∈ range (K+1), v * y v = c * m) :
    (∀ i, load x i = c) ∨
      ∃ C, c ≤ C ∧ Height x C ∧ ∃ i, load x i < C := by
  by_cases h : ∀ i, load x i = c
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨r,hr⟩ := h
  have hm : (univ : Finset (Fin m)).Nonempty := ⟨r,mem_univ _⟩
  obtain ⟨i,_,hi⟩ := exists_max_image univ (load x) hm
  have hi' (j : Fin m) := hi j (mem_univ j)
  have ht := loads_total hY hs
  have hc : ∑ _i : Fin m, c = c * m := by simp [mul_comm]
  have hd : c < load x i := by
    by_contra! hn
    have hl : ∑ j, load x j < ∑ _j : Fin m, c :=
      sum_lt_sum (fun j _ => (hi' j).trans hn)
        ⟨r,mem_univ _,lt_of_le_of_ne ((hi' r).trans hn) hr⟩
    omega
  refine ⟨load x i - 1,by omega,⟨fun j => by have := hi' j; omega,i,by omega⟩,?_⟩
  by_contra! hn
  have hf := flat_of_small_spread hY hs (fun j k => by have := hi' j; have := hn k; omega)
  exact hr (hf r)

theorem initial_best {y : ℕ → ℕ} (hmass : ∑ v ∈ range (K+1), y v = (k+1)*m) :
    ∃ x : Table k m, inventory x = countMultiset K y ∧ Ordered x ∧ Best x := by
  obtain ⟨x,⟨hx,ho⟩,h⟩ := minimal hmass
  exact ⟨x,hx,ho,fun z hz => h z (hz.trans hx)⟩

theorem obstruction_of_failure {y : ℕ → ℕ} (hK : K ≤ c)
    (hy : ∀ v, v < K → y (v+1) ≤ y v)
    (hmass : ∑ v ∈ range (K+1), y v = (k+1)*m)
    (hs : ∑ v ∈ range (K+1), v * y v = c * m)
    (bad : ¬ ∃ bs : Fin m → Multiset ℕ, (∀ i, IsBlock (k+1) K c (bs i)) ∧
      ∑ i, bs i = countMultiset K y) :
    ∃ x : Table k m, ∃ C, inventory x = countMultiset K y ∧ Ordered x ∧
      Best x ∧ c ≤ C ∧ Height x C ∧ (∃ i, load x i < C) ∧ ∀ H, ¬ Cut x C H := by
  obtain ⟨x,hx,ho,hb⟩ := initial_best hmass
  rcases strict_or_flat hx hs with done | ⟨C,hc,hD,hl⟩
  · exact (bad (blocks hx done)).elim
  obtain ⟨i,hi⟩ := hD.2
  exact ⟨x,C,hx,ho,hb,hc,hD,hl,fun _ =>
    noCut hx ho hy (hK.trans hc) ⟨i,by omega⟩ hl⟩


abbrev Place (k : ℕ) := Option (Fin k)

def entry (x : Table k m) (i : Fin m) : Place k → ℕ
  | none => x.tag i
  | some j => x.low i j

def transp (x : Table k m) (i : Fin m) (a : Place k) (r : Fin m) (b : Place k) :
    Table k m :=
  let s := Equiv.swap (i,a) (r,b)
  let f := fun (j : Fin m) (d : Place k) => entry x (s (j,d)).1 (s (j,d)).2
  ⟨fun j d => f j (some d), fun j => f j none⟩

def sameClass (a b : Place k) : Prop := a = none ↔ b = none

section
variable {x : Table k m} {i r j : Fin m} {a b d : Place k}

theorem moved :
    entry (transp x i a r b) j d =
      let q := Equiv.swap (i,a) (r,b) (j,d)
      entry x q.1 q.2 := by
  cases d <;> rfl

theorem movedLeft : entry (transp x i a r b) i a = entry x r b := by
  rw [moved, Equiv.swap_apply_left]

theorem movedRight : entry (transp x i a r b) r b = entry x i a := by
  rw [moved, Equiv.swap_apply_right]

theorem untouched (h₁ : (j,d) ≠ (i,a)) (h₂ : (j,d) ≠ (r,b)) :
    entry (transp x i a r b) j d = entry x j d := by
  rw [moved, Equiv.swap_apply_of_ne_of_ne h₁ h₂]

theorem transp_ordered (ho : Ordered x) (h : sameClass a b) :
    Ordered (transp x i a r b) := by
  have cls (t : Fin m) (p : Place k) :
      sameClass (Equiv.swap (i,a) (r,b) (t,p)).2 p := by
    rw [Equiv.swap_apply_def]
    unfold sameClass at *
    split_ifs with h₁ h₂
    · obtain ⟨_,rfl⟩ := Prod.mk.inj h₁
      exact h.symm
    · obtain ⟨_,rfl⟩ := Prod.mk.inj h₂
      exact h
    · rfl
  intro u v w
  change entry _ u (some w) ≤ entry _ v none
  rw [moved, moved]
  have ht := (cls v none).mpr rfl
  have hl : (Equiv.swap (i,a) (r,b) (u,some w)).2 ≠ none :=
    fun eq => (by have bad := (cls u (some w)).mp eq; cases bad)
  dsimp only
  rw [ht]
  cases hx : (Equiv.swap (i,a) (r,b) (u,some w)).2 with
  | none => exact (hl hx).elim
  | some j => exact ho _ _ j

theorem total_entries (x : Table k m) :
    inventory x = ∑ t : Fin m × Place k, ({entry x t.1 t.2} : Multiset ℕ) := by
  simp only [inventory,bag,Fintype.sum_prod_type,Fintype.sum_option,entry]

theorem transp_preserves : inventory (transp x i a r b) = inventory x := by
  rw [total_entries,total_entries]
  refine (sum_congr rfl fun t _ => ?_).trans (Equiv.sum_comp (Equiv.swap (i,a) (r,b))
    (fun t => ({entry x t.1 t.2} : Multiset ℕ)))
  rw [moved]

theorem load_as_sum (x : Table k m) (i : Fin m) :
    load x i = ∑ a : Place k, entry x i a := by
  rw [Fintype.sum_option]
  rfl

theorem transp_source (hne : i ≠ r) :
    load (transp x i a r b) i + entry x i a = load x i + entry x r b := by
  rw [load_as_sum,load_as_sum,← add_sum_erase _ _ (mem_univ a),
      ← add_sum_erase _ (entry x i) (mem_univ a),movedLeft]
  have hz : ∑ d ∈ univ.erase a, entry (transp x i a r b) i d =
      ∑ d ∈ univ.erase a, entry x i d := by
    apply sum_congr rfl
    exact fun d hd => untouched
      (fun e => (mem_erase.mp hd).1 (Prod.mk.inj e).2) (fun e => hne (Prod.mk.inj e).1)
  rw [hz]
  omega

theorem transp_target (hne : i ≠ r) :
    load (transp x i a r b) r + entry x r b = load x r + entry x i a := by
  have heq : transp x i a r b = transp x r b i a := by
    unfold transp
    rw [Equiv.swap_comm (i,a) (r,b)]
  rw [heq]
  exact transp_source hne.symm

theorem transp_other (hi : j ≠ i) (hr : j ≠ r) :
    load (transp x i a r b) j = load x j := by
  rw [load_as_sum,load_as_sum]
  exact sum_congr rfl fun _ _ => untouched
    (fun e => hi (Prod.mk.inj e).1) (fun e => hr (Prod.mk.inj e).1)

theorem energy_split (x : Table k m) (hne : i ≠ r) :
    energy x = load x i ^ 2 + load x r ^ 2 +
      ∑ j ∈ ({i,r} : Finset (Fin m))ᶜ, load x j ^ 2 := by
  unfold energy
  rw [← sum_add_sum_compl ({i,r} : Finset (Fin m))]
  simp [hne]

theorem transp_energy {v : ℕ} (hne : i ≠ r)
    (hi : entry x i a = v+1) (hr : entry x r b = v) :
    energy (transp x i a r b) + 2*load x i =
      energy x + 2*(load x r+1) := by
  let z := transp x i a r b
  have h1 := transp_source (x := x) (a := a) (b := b) hne
  have h2 := transp_target (x := x) (a := a) (b := b) hne
  have hs : load x i = load z i + 1 := by unfold z; omega
  have ht : load z r = load x r + 1 := by unfold z; omega
  have ho : ∑ j ∈ ({i,r} : Finset (Fin m))ᶜ, load z j ^ 2 =
      ∑ j ∈ ({i,r} : Finset (Fin m))ᶜ, load x j ^ 2 := by
    refine sum_congr rfl fun j hj => ?_
    simp only [mem_compl,mem_insert,mem_singleton,not_or] at hj
    exact congrArg (· ^ 2) (transp_other hj.1 hj.2)
  change energy z + _ = _
  rw [energy_split z hne, energy_split x hne, ho, hs, ht]
  ring

theorem best_boundary {v C : ℕ} (ho : Ordered x) (hb : Best x)
    (hc : sameClass a b) (hhi : load x i = C+1)
    (hi : entry x i a = v+1) (hr : entry x r b = v) : C ≤ load x r := by
  by_cases h : i = r
  · subst r; omega
  have he := hb _ (transp_preserves (i := i) (r := r)) (transp_ordered ho hc)
  have ht := transp_energy h hi hr
  omega
end


/-- Only unit transfers from a maximum row to a row one unit below it. -/
inductive Reach (x : Table k m) (C : ℕ) : Table k m → Prop where
  | start : Reach x C x
  | move {z : Table k m} {i r : Fin m} {a b : Place k} {v : ℕ} :
      Reach x C z → sameClass a b → load z i = C+1 → load z r = C →
      entry z i a = v+1 → entry z r b = v → Reach x C (transp z i a r b)

def Active (x : Table k m) (C v : ℕ) : Prop :=
  ∃ (z : Table k m) (i : Fin m) (j : Fin k),
    Reach x C z ∧ load z i = C+1 ∧ z.low i j = v

def Visited (x : Table k m) (C : ℕ) (r : Fin m) : Prop :=
  ∃ z : Table k m, Reach x C z ∧ load z r = C+1

section
variable {C v : ℕ} {x z : Table k m} {i r : Fin m} {a b : Place k}

theorem movedLoads (hi : load z i = C+1) (hr : load z r = C)
    (ha : entry z i a = v+1) (hb : entry z r b = v) :
    load (transp z i a r b) i = C ∧ load (transp z i a r b) r = C+1 := by
  have hn : i ≠ r := fun eq => by subst r; omega
  have hl := transp_source (x := z) (a := a) (b := b) hn
  have ht := transp_target (x := z) (a := a) (b := b) hn
  omega

theorem Reach.invariants (hz : Reach x C z) (ho : Ordered x) (hbest : Best x)
    (hh : Height x C) :
    inventory z = inventory x ∧ Ordered z ∧ Best z ∧ Height z C := by
  induction hz with
  | start => exact ⟨rfl,ho,hbest,hh⟩
  | @move u i r a b v _ he hi hr ha hb ih =>
    obtain ⟨hu,hord,hb',hmax⟩ := ih
    have hne : i ≠ r := fun eq => by subst r; omega
    have ee := transp_energy hne ha hb
    have eq : energy (transp u i a r b) = energy u := by omega
    obtain ⟨lc,ld⟩ := movedLoads hi hr ha hb
    refine ⟨transp_preserves.trans hu, transp_ordered hord he, ?_, ?_, ⟨r,ld⟩⟩
    · intro y hy hy'
      rw [eq]
      exact hb' y (hy.trans transp_preserves) hy'
    · intro j
      by_cases hji : j = i
      · subst j; omega
      by_cases hjr : j = r
      · subst j; omega
      rw [transp_other hji hjr]
      exact hmax.1 j

theorem unchanged_of_not_visited (hz : Reach x C z) (hn : ¬ Visited x C r) :
    ∀ a, entry z r a = entry x r a := by
  induction hz with
  | start => exact fun _ => rfl
  | @move u i s a b v hu he hi hs ha hb ih =>
    have hri : r ≠ i := fun ri => hn ⟨u,hu,ri.symm ▸ hi⟩
    have hrs : r ≠ s := by
      intro re
      subst r
      exact hn ⟨_,.move hu he hi hs ha hb,(movedLoads hi hs ha hb).2⟩
    intro d
    exact (untouched (fun e => hri (Prod.mk.inj e).1)
      (fun e => hrs (Prod.mk.inj e).1)).trans (ih d)

theorem visited_of_pred {j : Fin k} (ho : Ordered x) (hbest : Best x)
    (hh : Height x C) (ha : Active x C (v+1)) (hr : x.low r j = v) :
    Visited x C r := by
  obtain ⟨z,i,t,hz,hi,ht⟩ := ha
  have hsrc : entry z i (some t) = v+1 := ht
  by_contra hn
  have htgt : entry z r (some j) = v := (unchanged_of_not_visited hz hn _).trans hr
  obtain ⟨_,hzo,hzb,hzh⟩ := hz.invariants ho hbest hh
  have hs : sameClass (some t) (some j) := by simp [sameClass]
  have hle := best_boundary hzo hzb hs hi hsrc htgt
  have hn' : load z r ≠ C+1 := fun h => hn ⟨z,hz,h⟩
  have he : load z r = C := by have := hzh.1 r; omega
  exact hn ⟨_,.move hz hs hi he hsrc htgt,(movedLoads hi he hsrc htgt).2⟩

theorem first_visit (hz : Reach x C z) (hd : load z r = C+1)
    (p : Table k m → Prop)
    (hp : ∀ u, Reach x C u → load u r = C+1 →
      (∀ a, entry x r a ≤ entry u r a) → p u) :
    ∃ u, p u := by
  suffices aux : (∀ a, entry z r a = entry x r a) ∨ (∃ u, p u) by
    rcases aux with h|h
    · exact ⟨z,hp z hz hd (fun a => (h a).ge)⟩
    · exact h
  clear hd
  induction hz with
  | start => exact Or.inl fun a => rfl
  | @move w i s a b v hw he hi hs ha hb ih =>
    rcases ih with h|h
    · by_cases hri : r = i
      · subst r
        exact Or.inr ⟨w,hp w hw hi fun a => (h a).ge⟩
      by_cases hrs : r = s
      · subst s
        right
        refine ⟨_,hp _ (.move hw he hi hs ha hb) (movedLoads hi hs ha hb).2 ?_⟩
        intro d
        rw [← h d]
        by_cases hd : d=b
        · subst d
          rw [movedRight]
          omega
        · rw [untouched (fun e => hri (Prod.mk.inj e).1) (fun e => hd (Prod.mk.inj e).2)]
      left
      intro d
      exact (untouched (fun e => hri (Prod.mk.inj e).1)
        (fun e => hrs (Prod.mk.inj e).1)).trans (h d)
    · exact Or.inr h

theorem visited_lower (hz : Reach x C z) (hd : load z r = C+1) : C ≤ load x r := by
  induction hz with
  | start => omega
  | @move w i s a b v hw he hi hs ha hb ih =>
    by_cases hri : r = i
    · subst r; exact ih hi
    by_cases hrs : r = s
    · subst s
      by_contra! h
      have hne : ∀ u, Reach x C u → load u r = load x r := by
        intro u hu
        induction hu with
        | start => rfl
        | @move w' i' s' a' b' v' hw' he' hi' hs' ha' hb' ih' =>
          have h₁ : r ≠ i' := fun h' => by subst i'; omega
          have h₂ : r ≠ s' := fun h' => by subst s'; omega
          exact (transp_other h₁ h₂).trans ih'
      have := hne _ hw
      omega
    · rw [transp_other hri hrs] at hd
      exact ih hd
end


section
variable {x z : Table k m} {C v : ℕ}

theorem Reach.oldTag (hz : Reach x C z) (i : Fin m) :
    ∃ j, z.tag i = x.tag j := by
  induction hz generalizing i with
  | start => exact ⟨i,rfl⟩
  | @move w j s a b u hw hs hj hr ha hb ih =>
    let q := Equiv.swap (j,a) (s,b) (i,none)
    have h : q.2 = none := by
      unfold q
      unfold sameClass at hs
      rw [Equiv.swap_apply_def]
      split_ifs with h1 h2
      · exact hs.mp (Prod.mk.inj h1).2.symm
      · exact hs.mpr (Prod.mk.inj h2).2.symm
      · rfl
    obtain ⟨r,hq⟩ := ih q.1
    refine ⟨r, ?_⟩
    change entry _ i none = _
    rw [moved]
    change entry w q.1 q.2 = _
    rw [h]
    exact hq

theorem Reach.oldLow (hz : Reach x C z) (i : Fin m) (j : Fin k) :
    ∃ r a, z.low i j = x.low r a := by
  induction hz generalizing i j with
  | start => exact ⟨i,j,rfl⟩
  | @move w l s a b u hw hs hj hr ha hb ih =>
    let q := Equiv.swap (l,a) (s,b) (i,some j)
    have h : q.2 ≠ none := by
      dsimp only [q]
      unfold sameClass at hs
      rw [Equiv.swap_apply_def]
      split_ifs with h1 h2
      · simp only
        exact fun hn => by have hbad := (Prod.mk.inj h1).2.trans (hs.mpr hn); cases hbad
      · simp only
        exact fun hn => by have hbad := (Prod.mk.inj h2).2.trans (hs.mp hn); cases hbad
      · simp
    cases hq : q.2 with
    | none => exact (h hq).elim
    | some a' =>
      obtain ⟨r,b',hrb⟩ := ih q.1 a'
      refine ⟨r,b',?_⟩
      change entry _ i (some j) = _
      rw [moved]
      change entry w q.1 q.2 = _
      rw [hq]
      exact hrb

theorem active_bound (ho : Ordered x) (ha : Active x C v) (i : Fin m) :
    v ≤ x.tag i := by
  obtain ⟨z,l,t,hz,_,h⟩ := ha
  obtain ⟨r,b,e⟩ := hz.oldLow l t
  rw [← h,e]
  exact ho r i b

theorem cutoff_of_initial {H : ℕ} (ho : Ordered x) (hb : Best x)
    (hd : Height x C) (hu : ∀ i, H ≤ x.tag i)
    (hi : ∀ v, Active x C v → v ≤ H)
    (hl : ∀ v, v < H → Active x C (v+1)) : Cut x C H := by
  refine ⟨hu,?_,?_⟩
  · intro i h j
    have := hd.1 i
    exact hi _ ⟨x,i,j,.start,by omega,rfl⟩
  · rintro i ⟨j,h⟩
    obtain ⟨z,hz,he⟩ := visited_of_pred (r := i) (j := j) ho hb hd (hl _ h) rfl
    refine ⟨visited_lower hz he,fun t => ?_⟩
    let P : Table k m → Prop := fun _ => x.low i t ≤ H
    have hx : ∃ w, P w := by
      refine first_visit hz he P ?_
      intro w hw hu' hw'
      have e : x.low i t ≤ w.low i t := hw' (some t)
      exact e.trans (hi _ ⟨w,i,t,hw,hu',rfl⟩)
    exact hx.choose_spec

theorem has_gap (ho : Ordered x) (hb : Best x) (hd : Height x C)
    (hn : ∀ H, ¬ Cut x C H) :
    ∃ v, 0 < v ∧ ¬Active x C v ∧ Active x C (v+1) := by
  classical
  by_contra! hg
  have down : ∀ a, Active x C a → ∀ b, 0 < b → b ≤ a → Active x C b := by
    intro a
    induction a with
    | zero => intro _ b hb ha; omega
    | succ a ih =>
      intro h b hb hba
      by_cases he : b=a+1
      · exact he.symm ▸ h
      have h' : Active x C a := by
        by_contra hx
        exact hg a (by omega) hx h
      exact ih h' b hb (by omega)
  obtain ⟨i,_⟩ := hd.2
  let S := (range (x.tag i+1)).filter (fun v => v=0 ∨ Active x C v)
  have h0 : 0 ∈ S := by simp [S]
  let H := S.max' ⟨0,h0⟩
  have hhi : H = 0 ∨ Active x C H := (mem_filter.mp (S.max'_mem _)).2
  refine hn H (cutoff_of_initial ho hb hd ?_ ?_ ?_)
  · intro r
    exact hhi.elim (fun h => by omega) (fun h => active_bound ho h r)
  · intro a ha
    exact le_max' S a (mem_filter.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le (active_bound ho ha i)),Or.inr ha⟩)
  · intro a ha
    exact hhi.elim (fun h => by omega) (fun h => down _ h _ (by omega) (by omega))

theorem gap_of_failure {y : ℕ → ℕ} (hK : K ≤ c)
    (hy : ∀ v, v < K → y (v+1) ≤ y v)
    (hmass : ∑ v ∈ range (K+1), y v = (k+1)*m)
    (hs : ∑ v ∈ range (K+1), v * y v = c * m)
    (bad : ¬ ∃ bs : Fin m → Multiset ℕ, (∀ i, IsBlock (k+1) K c (bs i)) ∧
      ∑ i, bs i = countMultiset K y) :
    ∃ x : Table k m, ∃ C v, inventory x = countMultiset K y ∧ Ordered x ∧ Best x ∧
      c ≤ C ∧ Height x C ∧ (∃ i, load x i < C) ∧
      0 < v ∧ ¬ Active x C v ∧ Active x C (v+1) := by
  obtain ⟨x,C,hY,ho,hb,hc,hd,hl,hn⟩ := obstruction_of_failure hK hy hmass hs bad
  obtain ⟨v,hv,hgap,hplus⟩ := has_gap ho hb hd hn
  exact ⟨x,C,v,hY,ho,hb,hc,hd,hl,hv,hgap,hplus⟩

end


/-- The marked row and all rows carrying a missing predecessor. -/
def cohort (z : Table k m) (i : Fin m) (v : ℕ) : Finset (Fin m) :=
  insert i (univ.filter fun r => ∃ j, z.low r j = v)

structure Witness (x z : Table k m) (C v : ℕ) (i : Fin m) (j : Fin k) : Prop where
  ord : Ordered x
  best : Best x
  height : Height x C
  gap : ¬ Active x C v
  path : Reach x C z
  hot : load z i = C+1
  plus : z.low i j = v+1

namespace Witness
variable {x z : Table k m} {C v : ℕ} {i r s : Fin m} {j a b : Fin k}

theorem strict (w : Witness x z C v i j) (r : Fin m) : v < z.tag r := by
  have ho := (w.path.invariants w.ord w.best w.height).2.1
  have h := ho i r j
  rw [w.plus] at h
  exact h

theorem low_ne (w : Witness x z C v i j) (a : Fin k) : z.low i a ≠ v :=
  fun h => w.gap ⟨z,i,a,w.path,w.hot,h⟩

theorem flat (w : Witness x z C v i j) (ha : z.low r a = v) : load z r = C := by
  obtain ⟨_,ho,hb,hh⟩ := w.path.invariants w.ord w.best w.height
  have h := best_boundary (i := i) (r := r) (a := some j) (b := some a)
    (v := v) ho hb (by simp [sameClass]) w.hot w.plus ha
  have hn : load z r ≠ C+1 := fun t => w.gap ⟨z,r,a,w.path,t,ha⟩
  have := hh.1 r
  omega

theorem switch (w : Witness x z C v i j) (ha : z.low r a = v) :
    Witness x (transp z i (some j) r (some a)) C v r a := by
  have hsrc : entry z i (some j) = v+1 := w.plus
  have hdst : entry z r (some a) = v := ha
  have hr := w.flat ha
  refine ⟨w.ord,w.best,w.height,w.gap,
    .move w.path (by simp [sameClass]) w.hot hr hsrc hdst,
    (movedLoads w.hot hr hsrc hdst).2,?_⟩
  change entry _ r (some a) = _
  rw [movedRight]
  exact w.plus

theorem unique (w : Witness x z C v i j) (ha : z.low r a = v)
    (hb : z.low r b = v) : a = b := by
  by_contra h
  have hn : r ≠ i := fun e => by subst r; exact w.low_ne _ ha
  apply (w.switch ha).low_ne b
  change entry _ r (some b) = _
  rw [untouched (fun e => hn (Prod.mk.inj e).1)
    (fun e => h (Option.some.inj (Prod.mk.inj e).2.symm))]
  exact hb

theorem countRow (w : Witness x z C v i j) (r : Fin m) :
    Multiset.count v (bag z r) = if ∃ a, z.low r a = v then 1 else 0 := by
  have ht : z.tag r ≠ v := (w.strict r).ne'
  simp only [bag,Multiset.count_add,Multiset.count_singleton,Multiset.count_sum',
    if_neg (Ne.symm ht),zero_add]
  by_cases h : ∃ a, z.low r a = v
  · rw [if_pos h]
    obtain ⟨a,ha⟩ := h
    have he (b : Fin k) : v = z.low r b ↔ b = a :=
      ⟨fun hb => w.unique hb.symm ha,fun e => e.symm ▸ ha.symm⟩
    simp [he]
  · rw [if_neg h]
    exact sum_eq_zero fun a _ => if_neg (fun e => h ⟨a,e.symm⟩)

theorem size (w : Witness x z C v i j) {y : ℕ → ℕ}
    (hx : inventory x = countMultiset K y) : (cohort z i v).card = y v+1 := by
  have hz := (w.path.invariants w.ord w.best w.height).1.trans hx
  have hv : v ≤ K := (w.strict i).le.trans (entryTag hz i)
  have h : Multiset.count v (inventory z) =
      (univ.filter fun r => ∃ a, z.low r a = v).card := by
    rw [inventory,Multiset.count_sum']
    simp only [w.countRow,← Finset.sum_filter,sum_const,smul_eq_mul,mul_one]
  rw [hz, inventory_count y hv] at h
  have hi : i ∉ (univ.filter fun r => ∃ a, z.low r a = v) := by simp [w.low_ne]
  rw [cohort,card_insert_of_notMem hi,h]

theorem simultaneous (w : Witness x z C v i j)
    (hr : r ∈ cohort z i v) (hs : s ∈ cohort z i v) (hne : r ≠ s) :
    ∃ u : Table k m, Reach x C u ∧ load u r = C+1 ∧ load u s = C ∧
      u.tag = z.tag ∧ ∃ a, u.low s a = v := by
  simp only [cohort,mem_insert,mem_filter,mem_univ,true_and] at hr hs
  rcases hr with hi|⟨a,ha⟩
  · subst r
    obtain ⟨b,hb⟩ := hs.resolve_left hne.symm
    exact ⟨z,w.path,w.hot,w.flat hb,rfl,b,hb⟩
  let u := transp z i (some j) r (some a)
  have wt := w.switch ha
  have ht : u.tag = z.tag := by
    funext p
    change entry u p none = _
    rw [untouched (by simp) (by simp)]
    rfl
  refine ⟨u,wt.path,wt.hot,?_,ht,?_⟩
  · rcases hs with e|⟨b,hb⟩
    · subst s
      exact (movedLoads (a := some j) (b := some a) (v := v) w.hot (w.flat ha) w.plus ha).1
    · have hsi : s ≠ i := fun e => by subst s; exact w.low_ne _ hb
      exact (transp_other hsi hne.symm).trans (w.flat hb)
  · rcases hs with e|⟨b,hb⟩
    · subst s
      refine ⟨j,?_⟩
      change entry u i (some j) = _
      rw [movedLeft]
      exact ha
    · have hsi : s ≠ i := fun e => by subst s; exact w.low_ne _ hb
      refine ⟨b,?_⟩
      change entry u s (some b) = _
      rw [untouched (fun e => hsi (Prod.mk.inj e).1) (fun e => hne.symm (Prod.mk.inj e).1)]
      exact hb

theorem tag_separation (w : Witness x z C v i j)
    (hr : r ∈ cohort z i v) (hs : s ∈ cohort z i v) :
    z.tag r ≠ z.tag s+1 := by
  intro hadj
  have hn : r ≠ s := fun h => by subst r; omega
  obtain ⟨u,hu,h1,h2,ht,b,hb⟩ := w.simultaneous hr hs hn
  have hl : entry u r none = z.tag s+1 := by change u.tag r = _; rw [ht,hadj]
  have hl' : entry u s none = z.tag s := by change u.tag s = _; rw [ht]
  apply w.gap
  refine ⟨_,s,b,.move hu (by rfl) h1 h2 hl hl',(movedLoads h1 h2 hl hl').2,?_⟩
  change entry _ s (some b) = _
  rw [untouched (by simp) (by simp)]
  exact hb
end Witness


def tagSet (z : Table k m) (i : Fin m) (v : ℕ) :=
  (cohort z i v).image z.tag

theorem tagCount_bound {z : Table k m} {y : ℕ → ℕ} (hZ : inventory z = countMultiset K y)
    {p : ℕ} (hp : p ≤ K) : (∑ r, if p = z.tag r then 1 else 0) ≤ y p := by
  rw [← inventory_count y hp,← hZ, inventory,Multiset.count_sum']
  apply sum_le_sum
  intro r _
  rw [bag,Multiset.count_add,Multiset.count_singleton]
  exact Nat.le_add_right _ _

theorem image_weight {z : Table k m} {y : ℕ → ℕ} (hZ : inventory z = countMultiset K y)
    (S : Finset (Fin m)) : S.card ≤ ∑ p ∈ S.image z.tag, y p := by
  let f (p : ℕ) (r : Fin m) := if p = z.tag r then 1 else 0
  have h (r : Fin m) (hr : r ∈ S) : (∑ p ∈ S.image z.tag, f p r) = 1 := by
    simp [f,mem_image_of_mem z.tag hr]
  calc
    S.card = ∑ _r ∈ S, (1 : ℕ) := by simp
    _ = ∑ r ∈ S, ∑ p ∈ S.image z.tag, f p r := sum_congr rfl fun r hr => (h r hr).symm
    _ = ∑ p ∈ S.image z.tag, ∑ r ∈ S, f p r := sum_comm
    _ ≤ ∑ p ∈ S.image z.tag, y p := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      exact (sum_le_sum_of_subset (subset_univ S)).trans (tagCount_bound hZ (entryTag hZ i))

theorem separated_obstruction {y : ℕ → ℕ} (hK : K ≤ c)
    (hy : ∀ v, v < K → y (v+1) ≤ y v)
    (hmass : ∑ v ∈ range (K+1), y v = (k+1)*m)
    (hs : ∑ v ∈ range (K+1), v * y v = c * m)
    (bad : ¬ ∃ bs : Fin m → Multiset ℕ, (∀ i, IsBlock (k+1) K c (bs i)) ∧
      ∑ i, bs i = countMultiset K y) :
    ∃ v : ℕ, ∃ P : Finset ℕ, 0 < v ∧
      (∀ p ∈ P, v < p ∧ p ≤ K) ∧ (∀ p ∈ P, p+1 ∉ P) ∧
      y v < ∑ p ∈ P, y p ∧ 2 ≤ P.card := by
  obtain ⟨x,C,v,hx,ho,hb,_,hd,_,hv,hg,z,i,j,hz,hi,hj⟩ :=
    gap_of_failure hK hy hmass hs bad
  have w : Witness x z C v i j := ⟨ho,hb,hd,hg,hz,hi,hj⟩
  have hZ := (hz.invariants ho hb hd).1.trans hx
  let P := tagSet z i v
  have hl : ∀ p ∈ P, v < p ∧ p ≤ K := by
    intro p hp
    obtain ⟨r,_,rfl⟩ := mem_image.mp hp
    exact ⟨w.strict r,entryTag hZ r⟩
  have hw : y v < ∑ p ∈ P, y p := by
    apply Nat.lt_of_succ_le
    change y v+1 ≤ _
    rw [← w.size hx]
    exact image_weight hZ _
  refine ⟨v,P,hv,hl,?_,hw,?_⟩
  · intro p hp hq
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
    obtain ⟨s,ht,he⟩ := mem_image.mp hq
    exact w.tag_separation ht hr he
  · have hu : (∑ p ∈ P, y p) ≤ P.card * y v := by
      simpa using (sum_le_sum (s := P) (f := y) (g := fun _ => y v)
        fun p hp => noninc hy (hl p hp).1.le (hl p hp).2)
    by_contra! h
    have hm : P.card * y v ≤ 1*y v := Nat.mul_le_mul_right _ (by omega)
    omega


theorem blocks_of_separated_bound {n : ℕ} {y : ℕ → ℕ} (hn : 2 ≤ n) (hK : K ≤ c)
    (hy : ∀ v, v < K → y (v+1) ≤ y v)
    (hmass : ∑ v ∈ range (K+1), y v = n*m)
    (hs : ∑ v ∈ range (K+1), v * y v = c * m)
    (hcap : ∀ v : ℕ, ∀ P : Finset ℕ, 0 < v →
      (∀ p ∈ P, v < p ∧ p ≤ K) → (∀ p ∈ P, p+1 ∉ P) →
      2 ≤ P.card → ∑ p ∈ P, y p ≤ y v) :
    ∃ bs : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (bs i)) ∧
      ∑ i, bs i = countMultiset K y := by
  cases n with
  | zero => omega
  | succ k =>
    by_contra bad
    obtain ⟨v,P,hv,hr,hsep,hw,hp⟩ := separated_obstruction hK hy hmass hs bad
    exact (not_le.mpr hw) (hcap v P hv hr hsep hp)


def tagMass (z : Table k m) (p : ℕ) := ∑ r, if p = z.tag r then 1 else 0

def upperPart (K m J : ℕ) (y : ℕ → ℕ) (p : ℕ) :=
  if p = J then m - ∑ s ∈ Ioc J K, y s else y p

def EdgeIndex (K m : ℕ) (y : ℕ → ℕ) (J : ℕ) : Prop :=
  J ≤ K ∧ (∑ s ∈ Ioc J K, y s) < m ∧ m ≤ y J + ∑ s ∈ Ioc J K, y s

section
variable {J : ℕ} {z : Table k m} {y : ℕ → ℕ} {i : Fin m}

theorem sum_tagMass (z : Table k m) (T : Finset ℕ) :
    ∑ p ∈ T, tagMass z p = (univ.filter (fun r => z.tag r ∈ T)).card := by
  unfold tagMass
  rw [sum_comm]
  simp

theorem fullTags (hZ : inventory z = countMultiset K y) (ho : Ordered z)
    (hi : z.tag i = J) {p : ℕ} (hp : J < p) (hp' : p ≤ K) :
    tagMass z p = y p := by
  have hlow (r : Fin m) (a : Fin k) : p ≠ z.low r a := by
    have := ho r i a
    omega
  rw [← inventory_count y hp',← hZ]
  simp only [inventory,bag,Multiset.count_sum', Multiset.count_add,Multiset.count_singleton,
    if_neg (hlow _ _),sum_const_zero,add_zero,tagMass]

theorem threshold (hZ : inventory z = countMultiset K y) (ho : Ordered z)
    (hi : z.tag i = J) (hmin : ∀ r, J ≤ z.tag r) :
    EdgeIndex K m y J ∧ ∀ p ≥ J, p ≤ K → tagMass z p = upperPart K m J y p := by
  have ht : J ≤ K := hi ▸ entryTag hZ i
  have hset : ∑ p ∈ Ioc J K, tagMass z p = ∑ p ∈ Ioc J K, y p :=
    sum_congr rfl fun p hp => fullTags hZ ho hi (mem_Ioc.mp hp).1 (mem_Ioc.mp hp).2
  have htotal : ∑ p ∈ insert J (Ioc J K), tagMass z p = m := by
    rw [sum_tagMass]
    have he : univ.filter (fun r => z.tag r ∈ insert J (Ioc J K)) = univ := by
      apply filter_true_of_mem
      intro r _
      have := hmin r
      have := entryTag hZ r
      simp only [mem_insert,mem_Ioc]
      omega
    rw [he,card_univ,Fintype.card_fin]
  rw [sum_insert (by simp),hset] at htotal
  have hpos : 0 < tagMass z J :=
    sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,mem_univ _,by simp [hi]⟩
  have hle : tagMass z J ≤ y J := tagCount_bound hZ ht
  refine ⟨⟨ht, by omega, by omega⟩,?_⟩
  intro p hJ hp'
  unfold upperPart
  split_ifs with h
  · subst p; omega
  exact fullTags hZ ho hi (by omega) hp'

theorem exactMassLower (z : Table k m) (S : Finset (Fin m)) :
    S.card ≤ ∑ p ∈ S.image z.tag, tagMass z p := by
  rw [sum_tagMass]
  exact card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _,mem_image_of_mem z.tag hi⟩

theorem cap_with_pivot {r : Fin m} {a : Fin k} {d : ℕ}
    (h : ∀ j, z.low r j ≤ J) (he : z.low r a = d) :
    load z r ≤ z.tag r + d + (k-1)*J := by
  unfold load
  rw [← add_sum_erase _ _ (mem_univ a),he]
  have hq : (∑ j ∈ (univ : Finset (Fin k)).erase a, z.low r j) ≤ (k-1)*J := by
    have hh := sum_le_sum (s := (univ : Finset (Fin k)).erase a)
      (f := z.low r) (g := fun _ => J) fun j _ => h j
    simpa only [sum_const, card_erase_of_mem (mem_univ a),
      card_univ, Fintype.card_fin, smul_eq_mul] using hh
  omega

theorem Witness.window {x : Table k m} {C v : ℕ} {j : Fin k}
    (w : Witness x z C v i j) (hi : ∀ r a, z.low r a ≤ J)
    {p : ℕ} (hp : p ∈ tagSet z i v) :
    C ≤ p + v + (k-1)*J ∧ p+v ≤ C := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
  simp only [cohort,mem_insert,mem_filter,mem_univ,true_and] at hr
  have lo (r : Fin m) (a : Fin k) : z.tag r + z.low r a ≤ load z r :=
    Nat.add_le_add_left (single_le_sum (f := z.low r) (fun _ _ => Nat.zero_le _) (mem_univ a)) _
  rcases hr with h | ⟨a,ha⟩
  · subst r
    have h := cap_with_pivot (hi i) w.plus
    have h' := lo i j
    have := w.hot
    have := w.plus
    omega
  · have h := cap_with_pivot (hi r) ha
    have h' := lo r a
    have := w.flat ha
    omega
end

theorem sharp_obstruction {y : ℕ → ℕ} (hK : K ≤ c)
    (hy : ∀ v, v < K → y (v+1) ≤ y v)
    (hmass : ∑ v ∈ range (K+1), y v = (k+1)*m)
    (hs : ∑ v ∈ range (K+1), v * y v = c * m)
    (bad : ¬ ∃ bs : Fin m → Multiset ℕ, (∀ i, IsBlock (k+1) K c (bs i)) ∧
      ∑ i, bs i = countMultiset K y) :
    ∃ J v : ℕ, ∃ P : Finset ℕ,
      EdgeIndex K m y J ∧ 0 < v ∧ v < J ∧
      (∀ p ∈ P, J ≤ p ∧ p ≤ K ∧ c ≤ p + v + (k-1)*J) ∧
      (∀ p ∈ P, p+1 ∉ P) ∧
      y v < ∑ p ∈ P, upperPart K m J y p ∧ 2 ≤ P.card := by
  obtain ⟨x,C,v,hx,ho,hb,hc,hd,_,hv,hg,z,i,j,hz,hi,hj⟩ :=
    gap_of_failure hK hy hmass hs bad
  have w : Witness x z C v i j := ⟨ho,hb,hd,hg,hz,hi,hj⟩
  obtain ⟨h1,h2,_⟩ := hz.invariants ho hb hd
  have hZ := h1.trans hx
  obtain ⟨r,_,hr⟩ := exists_min_image univ z.tag ⟨i,mem_univ _⟩
  let J := z.tag r
  have hmin : ∀ s, J ≤ z.tag s := fun s => hr s (mem_univ _)
  obtain ⟨hJ,he⟩ := threshold hZ h2 (i := r) rfl hmin
  let P := tagSet z i v
  have hl : ∀ p ∈ P, J ≤ p ∧ p ≤ K ∧ c ≤ p+v+(k-1)*J := by
    intro p hp
    have h := w.window (J := J) (fun t a => h2 t r a) hp
    obtain ⟨s,_,rfl⟩ := mem_image.mp hp
    exact ⟨hmin s,entryTag hZ s,hc.trans h.1⟩
  have hw : y v < ∑ p ∈ P, upperPart K m J y p := by
    rw [← sum_congr rfl (fun p hp => he p (hl p hp).1 (hl p hp).2.1)]
    have h := exactMassLower z (cohort z i v)
    rw [w.size hx] at h
    exact h
  refine ⟨J,v,P,hJ,hv,w.strict r,hl,?_,hw,?_⟩
  · intro p hp hq
    obtain ⟨s,hs',rfl⟩ := mem_image.mp hp
    obtain ⟨t,ht,he'⟩ := mem_image.mp hq
    exact w.tag_separation ht hs' he'
  · have hu : (∑ p ∈ P, upperPart K m J y p) ≤ P.card * y v := by
      have point (p : ℕ) (hp : p ∈ P) : upperPart K m J y p ≤ y v := by
        have hpp := hl p hp
        rw [← he p hpp.1 hpp.2.1]
        exact (tagCount_bound hZ hpp.2.1).trans (noninc hy ((w.strict r).le.trans hpp.1) hpp.2.1)
      simpa using (sum_le_sum (s := P) (f := upperPart K m J y)
        (g := fun _ => y v) point)
    by_contra! h
    have hm : P.card * y v ≤ 1*y v := Nat.mul_le_mul_right _ (by omega)
    omega

end Tagged
end OMA.S_finance_monotone_count_vector_blocks
