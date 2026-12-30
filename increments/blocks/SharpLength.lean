import BalanceLengths

/-!
Sharpness of the padding criterion without monotonicity.
The missing labels violate the original conjecture's hypotheses.
Liuning Peng with OpenAI Codex.
-/
namespace BlockTrade
open Finset

/-- For m=r+1, the equal-weight bags consisting of K ones and r singleton
K's are short of the zero threshold by one at n=K−1. Every rearrangement
into bags of weight K has a bag of length K. -/
theorem sharp (K r : ℕ) (hK : 3 ≤ K) (hr : 1 ≤ r) :
    let S := Multiset.replicate K 1 + Multiset.replicate r K
    let z := (K-2)*r-1
    S.card + z = (K-1)*(r+1) ∧ z+1=(K-2)*r ∧
    (∃ F : Fin (r+1) → Bag, (∀ i, (F i).sum=K) ∧ ∑ i, F i=S) ∧
    ∀ G : Fin (r+1) → Bag, (∀ i, (G i).sum=K) → ∑ i, G i=S →
      ∃ i, (G i).card=K := by
  intro S z
  have positive := Nat.mul_pos (show 0<K-2 by omega) hr
  have zz : z+1=(K-2)*r := by unfold z;omega
  refine ⟨?_,zz,?_,?_⟩
  · have sz : S.card=K+r := by simp [S]
    have e : K-1=K-2+1 := by omega
    rw [sz,e,Nat.add_mul,one_mul,Nat.mul_succ];omega
  · let F : Fin (r+1) → Bag := Fin.cons (Multiset.replicate K 1) (fun _ => {K})
    refine ⟨F,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simp [F,Multiset.sum_replicate,smul_eq_mul]
      | succ j => simp [F]
    · simp [F,S,Fin.sum_univ_succ,Multiset.nsmul_singleton]
  · intro G weight total
    have one : 1 ∈ ∑ i, G i := by
      rw [total]
      exact Multiset.mem_add.mpr (.inl (Multiset.mem_replicate.mpr ⟨by omega,rfl⟩))
    obtain ⟨i,_,hi⟩ := Multiset.mem_sum.mp one
    have all (x) (hx : x ∈ G i) : x=1 := by
      have sx : x ∈ S := by rw [← total];exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hx⟩
      rcases Multiset.mem_add.mp sx with h|h
      · exact (Multiset.mem_replicate.mp h).2
      have big := (Multiset.mem_replicate.mp h).2
      obtain ⟨A,e⟩ := Multiset.exists_cons_of_mem hi
      rw [e,Multiset.mem_cons] at hx
      have xa := hx.resolve_left (by omega)
      obtain ⟨B,eb⟩ := Multiset.exists_cons_of_mem xa
      have w := weight i
      rw [e,eb,Multiset.sum_cons,Multiset.sum_cons] at w
      omega
    have eq (Z : Bag) (hz : ∀ x ∈ Z, x=1) : Z.card=Z.sum := by
      induction Z using Multiset.induction_on with
      | empty => simp
      | cons i T ih =>
        rw [Multiset.card_cons,Multiset.sum_cons,hz i (by simp),ih (fun x h => hz x (by simp [h]))]
        omega
    exact ⟨i,(eq _ all).trans (weight i)⟩
end BlockTrade
