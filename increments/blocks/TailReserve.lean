import TailWindow
import CyclicRows

/-!
Three complementary tests. If the clipped inventory is small, the
remainder uses few columns. A long upper tail then supplies a short
window for those columns. A short tail allows length repair directly.
Liuning Peng with OpenAI Codex.
-/
namespace Reserves
open Finset OMA.S_finance_monotone_count_vector_blocks
variable {K m n c t h L r a w : ℕ} {y : ℕ → ℕ}

lemma moment (wt : ∑ i ∈ range (K+1), i*y i=c*m) :
    (countMultiset K y).sum=c*m := by
  rw [countMultiset,Multiset.sum_sum,← wt]
  simp only [Multiset.sum_replicate,smul_eq_mul]
  exact sum_congr rfl fun i _ => mul_comm _ _

lemma complete_start (hm : 1≤m) (hy : ∀ i, i<K → y (i+1) ≤ y i)
    (mass : ∑ i ∈ range (K+1), y i=n*m)
    (wt : ∑ i ∈ range (K+1), i*y i=c*m)
    (hr : 3≤r) (enough : K+1≤r*r) (ak : a≤K) (full : m≤y a) (wide : 2*r≤a+1) :
    ∃ F : Fin m → Bag, (∀ i, IsBlock n K c (F i)) ∧ ∑ i, F i=countMultiset K y := by
  apply square (r:=r) (t:=1) hm ((multiset_card K y).trans mass) (moment wt)
    (fun _ h => member h) 0 hr le_rfl (by omega)
  simp only [one_nsmul,segment,scale_sum,zero_add,Multiset.nsmul_singleton]
  unfold countMultiset
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : 2*r≤K+1))
    (f:=fun i => Multiset.replicate (y i) i) (fun _ _ _ => Multiset.zero_le _))
  apply sum_le_sum
  intro i hi
  have cap : m≤y i := full.trans (decline hy (by have := mem_range.mp hi;omega) ak)
  have e : y i=m+(y i-m) := (Nat.add_sub_of_le cap).symm
  conv_rhs => rw [e,Multiset.replicate_add]
  exact le_add_of_nonneg_right (Multiset.zero_le _)

lemma low_window (hm : 1≤m) (mass : ∑ i ∈ range (K+1), y i=n*m)
    (small : h*m+(∑ i ∈ range (K+1), min m (y i)) < (K+1)*m) :
    (countMultiset K (fun i => y i%m)).card ≤ (K-h)*m := by
  let Z := countMultiset K (fun i => y i%m)
  let A := countMultiset K (fun i => y i/m)
  have e : countMultiset K y=Z +m • A := distribute_batches m K y
  have len := (multiset_card K y).trans mass
  rw [e,Multiset.card_add,Multiset.card_nsmul,mul_comm m] at len
  have le (i) (_ : i ∈ range (K+1)) : y i%m ≤ min m (y i) :=
    le_min (Nat.mod_lt _ hm).le (Nat.mod_le _ _)
  have cap := sum_le_sum le
  rw [← multiset_card] at cap
  change Z.card ≤ _ at cap ⊢
  have lt : h+n < K+1+A.card := by
    exact Nat.lt_of_mul_lt_mul_right (show (h+n)*m < (K+1+A.card)*m by
      rw [Nat.add_mul h n,Nat.add_mul (K+1)];omega)
  have top := Nat.mul_le_mul_right m (show n≤K-h+A.card by omega)
  rw [Nat.add_mul] at top;omega

lemma solve_barrier (hm : 1≤m) (hy : ∀ i, i<K → y (i+1) ≤ y i)
    (mass : ∑ i ∈ range (K+1), y i=n*m)
    (wt : ∑ i ∈ range (K+1), i*y i=c*m)
    (ak : a≤K) (full : m≤y a) (last : ∀ i, a<i → i≤K → y i<m)
    (small : h*m+(∑ i ∈ range (K+1), min m (y i)) < (K+1)*m)
    (wa : a+1≤w) (wtail : K-t≤w) (large : m<BlockTrade.tail K t y)
    (available : y 0/m + (K-h) + 1 + w ≤ n) :
    ∃ F : Fin m → Bag, (∀ i, IsBlock n K c (F i)) ∧ ∑ i, F i=countMultiset K y := by
  let A := countMultiset K (without y m a)
  let X := countMultiset K (leave y m a)
  let b := n-A.card
  have e : countMultiset K y=X+m • A := barrier_split hm full K
  have len := (multiset_card K y).trans mass
  rw [e,Multiset.card_add,Multiset.card_nsmul,mul_comm m] at len
  have an : A.card≤n := Nat.le_of_mul_le_mul_right (by omega : A.card*m≤n*m) hm
  have ad : b+A.card=n := Nat.sub_add_cancel an
  have nx : X.card=b*m := by
    have e : b*m+A.card*m=n*m := by rw [← Nat.add_mul,ad]
    omega
  have xb : b ≤ K-h+1 := by
    apply Nat.le_of_mul_le_mul_right _ hm
    rw [← nx,Nat.succ_mul]
    unfold X;rw [residual_size ak];exact Nat.add_le_add_right (low_window hm mass small) _
  have win : Window m w X := by
    apply barrier_window hy large (a:=a) _ _ wa wtail
    · simp [leave]
    intro i ai ik
    rw [leave,if_neg (by omega),add_zero,Nat.mod_eq_of_lt (last i ai ik)]
  obtain ⟨F,sz,ef,sf⟩ := chunks nx win
  have gr : Grow m A (A.card-without y m a 0) := runs m K _ (without_mono hy last)
  have q : without y m a 0 ≤ y 0/m := Nat.sub_le _ _
  have cap : Adjust m A 1 w := by
    exact (gr.start (by omega)).down (by omega)
  obtain ⟨G,cg,eg,sg⟩ := cap _ F sz sf
  rw [ef,← e] at eg
  have val := exact_of_spread G sg (c:=c) (by rw [← Multiset.sum_sum,eg];exact moment wt)
  refine ⟨G,fun i => ⟨(cg i).trans ad,?_, val i⟩, eg⟩
  intro v hv
  apply member (y:=y);rw [← eg];exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hv⟩
end Reserves
