import Interior
import CutSupply

/-!
Trim the outside pairs while preserving a decreasing residual. The
interior receives 2q copies of each label. Liuning Peng with OpenAI Codex.
-/
namespace RunCuts
open Finset PositiveBlocks
variable {n c r p q : ℕ} {A : Bag}

def takePairs (c q : ℕ) (y : ℕ → ℕ) (v : ℕ) :=
  min (2*q) (min (y v) (y (c-v)))

def restPairs (c q : ℕ) (y : ℕ → ℕ) (v : ℕ) := y v - takePairs c q y v

def outerPairs (c r q : ℕ) (y : ℕ → ℕ) : Bag :=
  ∑ i ∈ range (r-1), (takePairs c q y (i+1)) • pair c i

lemma rest_down (y : ℕ → ℕ) (hy : Down c y) : Down (c-1) (restPairs c q y) := by
  intro i j pi ij jc
  have left := hy i j pi ij (by omega)
  have right := hy (c-j) (c-i) (by omega) (by omega) (by omega)
  unfold restPairs takePairs
  omega

private lemma nsum (s : Finset ℕ) (f : ℕ → Bag) (q : ℕ) :
    q • (∑ i ∈ s, f i) = ∑ i ∈ s, q • f i := by
  induction q with
  | zero => simp
  | succ q ih => simp only [succ_nsmul,ih,sum_add_distrib]

lemma pairing_outer (pr : 1≤r) (mid : 2*r≤c) (y : ℕ → ℕ) (q : ℕ) :
    let f i := Multiset.replicate (takePairs c q y (i+1)) (i+1)
    (∑ i ∈ range (r-1), f i)+(∑ i ∈ Ico (c-r) (c-1), f i) = outerPairs c r q y := by
  intro f
  have eq : (∑ i ∈ range (r-1), f (c-2-i)) = ∑ i ∈ Ico (c-r) (c-1), f i := by
    apply sum_bij' (fun i _ => c-2-i) (fun i _ => c-2-i)
    · intro i hi;rw [mem_range] at hi;rw [mem_Ico];omega
    · intro i hi;rw [mem_Ico] at hi;rw [mem_range];omega
    · intro i hi;rw [mem_range] at hi;omega
    · intro i hi;rw [mem_Ico] at hi;omega
    · intros;rfl
  rw [← eq,← sum_add_distrib,outerPairs]
  apply sum_congr rfl;intro i hi
  have := mem_range.mp hi
  dsimp [f]
  have same : takePairs c q y (c-2-i+1)=takePairs c q y (i+1) := by
    unfold takePairs
    rw [show c-2-i+1=c-(i+1) by omega,show c-(c-(i+1))=i+1 by omega,min_comm (y (c-(i+1)))]
  rw [same,show c-2-i+1=c-(i+1) by omega,pair,nsmul_add,Multiset.nsmul_singleton,
    Multiset.nsmul_singleton]

lemma pairing_inner (pr : 1≤r) (mid : 2*r≤c) (y : ℕ → ℕ) (hy : Down c y)
    (avail : 2*q ≤ y (c-r)) :
    (∑ i ∈ middle c r, Multiset.replicate (takePairs c q y (i+1)) (i+1)) =
      q • inward c r := by
  have eq : (∑ i ∈ middle c r, ({c-(i+1)} : Bag)) =
      ∑ i ∈ middle c r, ({i+1} : Bag) := by
    unfold middle
    apply sum_bij' (fun i _ => c-2-i) (fun i _ => c-2-i)
    · intro i hi;rw [mem_Ico] at hi ⊢;omega
    · intro i hi;rw [mem_Ico] at hi ⊢;omega
    · intro i hi;rw [mem_Ico] at hi;omega
    · intro i hi;rw [mem_Ico] at hi;omega
    · intro i hi;rw [mem_Ico] at hi;rw [show c-2-i+1=c-(i+1) by omega]
  rw [inward,supply]
  simp only [pair,sum_add_distrib,eq]
  rw [nsmul_add,nsum,← sum_add_distrib]
  apply sum_congr rfl;intro i hi
  rw [middle,mem_Ico] at hi
  have a := hy (i+1) (c-r) (by omega) (by omega) (by omega)
  have b := hy (c-(i+1)) (c-r) (by omega) (by omega) (by omega)
  have z : takePairs c q y (i+1) = q+q := by unfold takePairs;omega
  rw [z,Multiset.replicate_add,Multiset.nsmul_singleton]

lemma reserve_split (pr : 1≤r) (mid : 2*r≤c) (y : ℕ → ℕ) (hy : Down c y)
    (avail : 2*q ≤ y (c-r)) :
    band c y = band (c-1) (restPairs c q y) + q • inward c r +
      outerPairs c r q y + Multiset.replicate (y c) c := by
  let f i := Multiset.replicate (takePairs c q y (i+1)) (i+1)
  have e : band (c-1) y = band (c-1) (restPairs c q y) + ∑ i ∈ range (c-1), f i := by
    unfold band
    rw [← sum_add_distrib]
    apply sum_congr rfl;intro i hi
    dsimp [f,restPairs]
    rw [← Multiset.replicate_add,Nat.sub_add_cancel (by unfold takePairs;omega)]
  have base : band c y = band (c-1) y + Multiset.replicate (y c) c := by
    cases c with
    | zero => omega
    | succ j => simp [band,sum_range_succ]
  have L : (∑ i ∈ range (r-1), f i)+(∑ i ∈ middle c r, f i) =
      ∑ i ∈ range (c-r), f i := sum_range_add_sum_Ico _ (by omega)
  have R : (∑ i ∈ range (c-r), f i)+(∑ i ∈ Ico (c-r) (c-1), f i) =
      ∑ i ∈ range (c-1), f i := sum_range_add_sum_Ico _ (by omega)
  have i : (∑ i ∈ middle c r, f i)=q • inward c r := pairing_inner pr mid y hy avail
  have o : (∑ i ∈ range (r-1), f i)+(∑ i ∈ Ico (c-r) (c-1), f i) = outerPairs c r q y :=
    pairing_outer pr mid y q
  rw [base,e,← R,← L,← o,i];ac_rfl

lemma leftover (hn : 2≤n) (mid : 2*r≤c) (y : ℕ → ℕ) (q : ℕ) :
    ∃ p, Short n c (outerPairs c r q y) ∧ (outerPairs c r q y).card=2*p ∧
      (outerPairs c r q y).sum=c*p := by
  let f i := takePairs c q y (i+1)
  have claim (S : Finset ℕ) (sub : S ⊆ range (r-1)) :
      ∃ p, Short n c (∑ i ∈ S, f i • pair c i) ∧ (∑ i ∈ S, f i • pair c i).card=2*p ∧
      (∑ i ∈ S, f i • pair c i).sum=c*p := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0,by simp [Short.empty]⟩
    | @insert i S hi ih =>
      have ic := mem_range.mp (sub (mem_insert_self i S))
      obtain ⟨p,ok,sz,wt⟩ := ih (fun _ h => sub (mem_insert_of_mem h))
      have wc : (pair c i).sum=c := by
        rw [pair,Multiset.sum_add,Multiset.sum_singleton,Multiset.sum_singleton];omega
      have sc : (pair c i).card=2 := by simp [pair]
      rw [sum_insert hi]
      exact ⟨f i+p,((Short.one wc (by omega)).copies _).add ok,
        by rw [Multiset.card_add,card_copies,sc,sz];ring,
        by rw [Multiset.sum_add,sum_copies,wc,wt];ring⟩
  exact claim _ (fun _ h => h)
end RunCuts
