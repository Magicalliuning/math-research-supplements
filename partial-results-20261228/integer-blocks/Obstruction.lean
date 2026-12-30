import Mathlib

/-!
Integer equal-load blocks for a non-increasing inventory.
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

@[simp] theorem score_single (p : ℕ → ℤ) (v : ℕ) : score p {v} = p v := by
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

end Tagged
end OMA.S_finance_monotone_count_vector_blocks

#print axioms OMA.S_finance_monotone_count_vector_blocks.Tagged.blocks
#print axioms OMA.S_finance_monotone_count_vector_blocks.Tagged.initial_best
#print axioms OMA.S_finance_monotone_count_vector_blocks.Tagged.noCut
#print axioms OMA.S_finance_monotone_count_vector_blocks.Tagged.obstruction_of_failure

