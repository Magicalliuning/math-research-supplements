import InteriorStock
import CutRange

/-!
The interior-layer criterion for arbitrary multiplicities.
Liuning Peng with OpenAI Codex.
-/
namespace RunCuts
open Finset PositiveBlocks OMA.S_finance_monotone_count_vector_blocks
variable {n K c m r q p : ℕ} {A : Bag}

/-- A long positive group contains at least n−1 entries beyond its
mandatory first two. Charge one pair of complete layers per such group. -/
theorem budget_inner (pr : 1≤r) (rn : r<n) (mid : 2*r≤c) (hn : 3≤n) (pc : 0<c) (pack : Pack c A)
    (bounds : ∀ v ∈ A, 0<v ∧ v<c) (total : A.sum=c*p)
    (budget : A.card < 2*p+(n-1)*(q+1)) : Short n c (A+q • inward c r) := by
  have unused_all : Short n c (inward c r) := unused (by omega) (range_mid pr)
  induction pack generalizing p q with
  | empty => rw [zero_add];exact unused_all.copies q
  | @cons B R w rest ih =>
    have lb (v) (hv : v ∈ B) := bounds v (by simp [hv])
    have lr (v) (hv : v ∈ R) := bounds v (by simp [hv])
    rw [Multiset.sum_add,w] at total
    rw [Multiset.card_add] at budget
    cases p with
    | zero => simp at total;omega
    | succ p =>
      rw [Nat.mul_succ] at total
      have tr : R.sum=c*p := by omega
      by_cases small : B.card ≤ n
      · have := at_least_two pc (fun v hv => (lb v hv).2) w
        rw [add_assoc]
        exact (Short.one w small).add (ih lr tr (by omega))
      · have bound := two_each rest pc (fun v hv => (lr v hv).2) tr
        cases q with
        | zero => rw [Nat.zero_add,mul_one] at budget;omega
        | succ q =>
          rw [Nat.mul_succ (n-1) (q+1)] at budget
          have top := repair_middle pr rn mid hn (fun v hv => (lb v hv).1) w
          have tail := ih lr tr (q:=q) (by omega)
          rw [succ_nsmul]
          convert top.add tail using 1
          ac_rfl

theorem inward_short (hn : 3≤n) (pr : 1≤r) (rn : r<n) (mid : 2*r≤c)
    (y : ℕ → ℕ) (down : Down c y) (wt : (band c y).sum=c*m)
    (avail : 2*q≤y (c-r))
    (room : (band c y).card + y c < 2*m + (n-1)*(q+1)) :
    Short n c (band c y) := by
  have pc : 1≤c := by omega
  let X := band (c-1) (restPairs c q y)
  let len := (middle c r).card
  have e : band c y = X + q • inward c r + outerPairs c r q y +
      Multiset.replicate (y c) c := reserve_split pr mid y down avail
  obtain ⟨a,o,cardO,sumO⟩ := leftover (n:=n) (by omega) mid y q
  have w := wt
  rw [e,Multiset.sum_add,Multiset.sum_add,Multiset.sum_add,sum_copies,middle_weight c pr,
    sumO,Multiset.sum_replicate,smul_eq_mul] at w
  have equ : X.sum + c*(q*len+a+y c) = c*m := by
    rw [← w];unfold len;ring
  have dv : c ∣ X.sum := (Nat.dvd_add_iff_left (dvd_mul_right c (q*len+a+y c))).mpr
    (by rw [equ];exact dvd_mul_right c m)
  have packed : Pack c X :=
    (positive_all c pc).small (by omega) _ (rest_down y down) dv
  obtain ⟨p,tp⟩ := dv
  have number : p+(q*len+a+y c)=m := by
    rw [tp,← Nat.mul_add] at equ
    exact Nat.eq_of_mul_eq_mul_left pc equ
  have limits (i) (hi : i ∈ X) : 0<i ∧ i<c := by have := band_mem hi;omega
  rw [e,Multiset.card_add,Multiset.card_add,Multiset.card_add,card_copies,middle_card,
    cardO,Multiset.card_replicate] at room
  unfold len at number
  have budget : X.card < 2*p + (n-1)*(q+1) := by nlinarith only [number,room]
  have tops : Short n c (Multiset.replicate (y c) c) := by
    simpa only [Multiset.nsmul_singleton] using
      (Short.one (A:=({c} : Bag)) (c:=c) (n:=n) (by simp) (by simp;omega)).copies (y c)
  rw [e]
  exact ((budget_inner pr rn mid hn pc packed limits tp budget).add o).add tops

/-- Counts beyond K are treated as zero, including for the top label c.
Assuming q disjoint double layers from r through c−r, the number of long runs is
at most q whenever the final strict inequality holds. -/
theorem middle_stock (hn : 3≤n) (pr : 1≤r) (rn : r<n) (mid : 2*r≤c) (pk : 1≤K) (kc : K≤c) (y : ℕ → ℕ)
    (hy : ∀ i, 1≤i → i<K → y (i+1)≤y i)
    (mass : ∑ i ∈ range (K+1), y i=n*m) (wt : ∑ i ∈ range (K+1), i*y i=c*m)
    (avail : 2*q≤if c-r≤K then y (c-r) else 0)
    (room : n*m+(if c≤K then y c else 0)<2*m+y 0+(n-1)*(q+1)) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧ ∑ i, B i=countMultiset K y := by
  let z := fun i => if i≤K then y i else 0
  have down : Down c z := by
    intro i j hi ij jc
    clear jc
    by_cases jk : j≤K
    · rw [show z i=y i by simp [z,show i≤K by omega],show z j=y j by simp [z,jk]]
      induction j,ij using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ih => exact (hy j (by omega) (by omega)).trans (ih (by omega))
    · simp [z,jk]
  have same : band c z=band K y := by
    unfold band
    rw [← sum_subset (range_mono kc) (f:=fun i => Multiset.replicate (z (i+1)) (i+1)) (by
      intro i _ hi
      rw [mem_range] at hi
      simp [z,show ¬i+1≤K by omega])]
    apply sum_congr rfl;intro i hi
    simp [z,show i+1≤K from mem_range.mp hi]
  apply lift y (by omega) mass wt
  rw [← same]
  have act : (band c z).sum=c*m := by rw [same,weight_total,wt]
  apply inward_short hn pr rn mid z down act (q:=q) avail
  · rw [same];change (band K y).card+(if c≤K then y c else 0)<_
    have := (mass_total K y).trans mass;omega

end RunCuts
