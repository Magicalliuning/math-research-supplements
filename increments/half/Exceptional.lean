import WeightBound

/-! A necessary neighborhood shape for an exact hit when the modulus
exceeds the number of adjustable vertices by two. -/
namespace OMA.S_half_connected_spanning_subgraphs.Tests
open SimpleGraph Finset Stars Colors Multi Bags
open scoped Classical
variable {n b r k K : ℕ} {c : Fin n → Fin 3} {f : Fin 3 → Fin n}

theorem tests_large (o : Fin n) (K : ℕ) (c : Fin n → Fin 3) (f : Fin 3 → Fin n) :
    K*2 ≤ testEdges K c f := by
  have hh (z : Fin n × Bool) : 1 ≤ (probe c f z.1 z.2).card := by
    rcases z with ⟨x,_|_⟩
    · exact card_pos.mpr ⟨x,mem_insert_self _ _⟩
    exact card_pos.mpr ⟨f (c x),mem_insert_self _ _⟩
  have h := sum_le_sum (s:=univ) (fun z _ => hh z)
  simp only [sum_const,smul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,mul_one] at h
  exact Nat.mul_le_mul_left K (show 2 ≤ ∑ z : Fin n × Bool,
    (probe c f z.1 z.2).card by have := o.isLt;omega)

theorem half_forces (o : Fin n) (h : Wide c b) (hf : Function.RightInverse f c)
    (hb : 2*K ≤ b) (hk : k+2 ≤ K) (T : Fans n r) (ht : ∀ i, Odd (W c (T i)))
    (U : Fans n k) (hu : ∀ i, 3 ≤ (U i).card) (hc : IsHalfConnected (assembled K c f T U)) :
    ∃ i, Exceptional c (U i) := by
  let G := assembled K c f T U
  have hm : k+3 ≤ G.edgeSet.ncard := by
    unfold G
    rw [assembled_size]
    have hh := tests_large o K c f
    omega
  have hd : 2^(k+2) ∣ connectingCount G := by
    have hx : 2^(k+3) ∣ 2*connectingCount G :=
      (show 2^(k+3) ∣ (2:ℕ)^G.edgeSet.ncard from Nat.pow_dvd_pow 2 hm).trans (dvd_of_eq (Eq.symm hc))
    rwa [pow_succ' 2 (k+2),Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at hx
  let z := testProduct c f (Setoid.ker c)^K
  have hp : 2^(k+2) ∣ 2*(z*mass c (stack T U)) := by
    have hw := (three o h hf hb (stack T U)).of_dvd (Nat.pow_dvd_pow 2 hk)
    exact Nat.modEq_zero_iff_dvd.mp (hw.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  rw [pow_succ' 2 (k+1),Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at hp
  have ho : Odd z := Nat.coprime_two_right.mp
    ((odd_tests hf (show Odd 3 from ⟨1,rfl⟩)).pow_left K)
  have hq := cancel_odd ho hp
  unfold mass at hq
  rw [stack_prod T U (W c)] at hq
  have hn : Odd (mass c T) := Nat.coprime_two_right.mp
    (Nat.coprime_prod_left_iff.mpr (fun i _ => Nat.coprime_two_right.mpr (ht i)))
  have hw := cancel_odd hn hq
  by_contra! hh
  have hel : ∀ i ∈ (univ : Finset (Fin k)), ¬ 4 ∣ W c (U i) :=
    fun i _ => mt (four_iff c _ (hu i)).mp (hh i)
  have hr := product_limit univ (fun i => W c (U i)) hel
  rw [card_univ,Fintype.card_fin] at hr
  exact hr hw

#print axioms tests_large
#print axioms half_forces
end OMA.S_half_connected_spanning_subgraphs.Tests
