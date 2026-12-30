import HalfStrip

/-!
All integer multiplicities for the two-plateau triple problem at c=3j+1.
Liuning Peng with OpenAI Codex.
-/
namespace UniformStrip
open Finset OMA.S_finance_monotone_count_vector_blocks
variable {m p c j : ℕ}

lemma flat_stock (hc : c=p*j+j+1) (y : ℕ → ℕ) (flat : Flat c j y) :
    countMultiset c y = (y 0) • line (j+1) + (y c) • tops c (line (p*j+1)) := by
  have split : c+1=j+1+(p*j+1) := by omega
  rw [countMultiset]
  conv_lhs => arg 1;rw [split]
  rw [sum_range_add,line,line,map_sum,dist,dist]
  congr 1
  · apply sum_congr rfl;intro i hi
    have := mem_range.mp hi
    rw [flat i (by omega),if_pos (by omega),Multiset.nsmul_singleton]
  · conv_rhs => rw [← sum_range_reflect (fun i => y c • tops c ({i} : Bag)) (p*j+1)]
    apply sum_congr rfl;intro i hi
    have := mem_range.mp hi
    have e (x : ℕ) : tops c {x} = {c-x} := Multiset.map_singleton _ _
    rw [e,Multiset.nsmul_singleton,flat _ (by omega),if_neg (by omega),
      show c-(p*j+1-1-i)=j+1+i by omega]

lemma from_flat_bundle (hc : c=p*j+j+1) (y : ℕ → ℕ) (flat : Flat c j y)
    (sz : ∑ v ∈ range (c+1), y v=(p+1)*m)
    (wt : ∑ v ∈ range (c+1), v*y v=c*m)
    (h : Bundle p (y 0 • line (j+1)) (y c • line (p*j+1))) : Sol p c m y := by
  have number := (flat_moments hc y flat sz wt).1
  have stock (x) (hx : x∈y c • line (p*j+1)) : x≤c := by
    have sub (l : ℕ) (a : x ∈ l • line (p*j+1)) : x∈line (p*j+1) := by
      induction l with
      | zero => simp at a
      | succ l ih => rw [succ_nsmul] at a;exact (Multiset.mem_add.mp a).elim ih id
    obtain ⟨v,hv,eq⟩ := Multiset.mem_sum.mp (sub _ hx)
    have := mem_range.mp hv
    have : x=v := Multiset.mem_singleton.mp eq
    omega
  obtain ⟨P,card,e,ok⟩ := h.rows stock
  have k : P.card=m := by
    rw [card,Multiset.card_nsmul,line,Multiset.card_sum,number]
    simp [mul_comm]
  obtain ⟨F,f,mem⟩ := enumerate P k
  rw [map_nsmul,← flat_stock hc y flat] at e
  exact ⟨F,fun i => ok _ (mem i),f.trans e⟩

theorem flat_triples (j m : ℕ) (y : ℕ → ℕ) (flat : Flat (3*j+1) j y)
    (sz : ∑ v ∈ range (3*j+1+1), y v=3*m)
    (wt : ∑ v ∈ range (3*j+1+1), v*y v=(3*j+1)*m) :
    ∃ F : Fin m → Bag, (∀ i, IsBlock 3 (3*j+1) (3*j+1) (F i)) ∧
      ∑ i, F i=countMultiset (3*j+1) y := by
  let c := 3*j+1
  have hc : c=2*j+j+1 := by unfold c;omega
  have h := (flat_moments (p:=2) hc y flat sz wt).2
  let d := 4*y c-y 0
  have le : y 0≤4*y c := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<j+1 by omega)
    nlinarith only [h,Nat.zero_le (y c)]
  have hd : d+y 0=4*y c := Nat.sub_add_cancel le
  have e : (j+1)*d=2*y c := by
    have q := congrArg (fun z => (j+1)*z) hd
    nlinarith only [q,h]
  have a : y 0 = (2*j+1)*d := by
    rw [Nat.add_mul,one_mul] at e
    rw [Nat.add_mul,one_mul,Nat.mul_assoc];omega
  apply from_flat_bundle hc y flat sz wt
  rcases show j=2*(j/2) ∨ j=2*(j/2)+1 by omega with je|jo
  · have de : d=2*(d/2) := by
      have eq : 2*((j/2)*d)+d=2*y c := by
        conv_rhs => rw [← e]
        conv_rhs => lhs;lhs;rw [je]
        ring
      omega
    have be : y c=(d/2)*(j+1) := by nlinarith only [e,congrArg (fun t => (j+1)*t) de]
    have ae : y 0=(d/2)*(2*(2*j+1)) := by
      rw [a];conv_lhs => rhs;rw [de]
      ring
    rw [ae,be,← times (d/2) (2*(2*j+1)),← times (d/2) (j+1)]
    exact (uniform 2 j).copies _
  · have be : y c=d*(j/2+1) := by
      have eq : 2*((j/2+1)*d)=2*y c := by
        conv_rhs => rw [← e]
        conv_rhs => lhs;lhs;rw [jo]
        ring
      rw [mul_comm];omega
    have hh : Bundle 2 ((2*j+1) • line (j+1)) ((j/2+1) • line (2*j+1)) := by
      have base := half (j/2)
      dsimp only at base
      rw [← jo] at base
      exact base
    rw [a,be,mul_comm (2*j+1),← times d (2*j+1),← times d (j/2+1)]
    exact hh.copies _
end UniformStrip
