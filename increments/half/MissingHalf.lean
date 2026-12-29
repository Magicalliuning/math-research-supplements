import ValuationGap

/-! The full low residue spectrum can persist after discarding every
neighborhood shape through which this construction could hit half. -/
namespace OMA.S_half_connected_spanning_subgraphs.Tests
open SimpleGraph Finset Stars Colors Multi Bags
open scoped Classical
variable {n b r k K d : ℕ} {c : Fin n → Fin 3} {f : Fin 3 → Fin n}

lemma big_graph (o : Fin n) (K : ℕ) (c : Fin n → Fin 3) {f : Fin 3 → Fin n}
    (hf : Function.RightInverse f c) (T : Fans n r) (U : Fans n k) :
    2*K+1 ≤ (assembled K c f T U).edgeSet.ncard := by
  have h : 0 < (graph c).edgeSet.ncard := by
    apply (Set.ncard_pos (Set.toFinite _)).mpr
    apply Exists.intro s(f 0,f 1)
    apply (mem_edgeSet _).mpr
    change c (f 0) ≠ c (f 1)
    rw [hf 0,hf 1]
    decide
  rw [assembled_size]
  have := tests_large o K c f
  omega

theorem need_exception (o : Fin n) (h : Wide c b) (hf : Function.RightInverse f c)
    (hb : 2*K ≤ b) (hk : k+2 ≤ 2*K) (T : Fans n r) (ht : ∀ i, Odd (W c (T i)))
    (U : Fans n k) (hu : ∀ i, 3 ≤ (U i).card) (hc : IsHalfConnected (assembled K c f T U)) :
    ∃ i, Exceptional c (U i) := by
  have hm := big_graph o K c hf T U
  have hx : 2^(k+3) ∣ 2*connectingCount (assembled K c f T U) := by
    rw [hc]
    exact Nat.pow_dvd_pow _ (by omega)
  rw [pow_succ' 2 (k+2),Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at hx
  exact forced_shape o h hf hb hk T ht U hu hx

theorem regular_words (o : Fin n) (h : Wide c b) (hf : Function.RightInverse f c)
    (hb : 2*(k+1) ≤ b) (hd : d ≤ b) (hk : 2*(k+1) ≤ d) (h4 : 4 ≤ d)
    (T : Fans n r) (ht : ∀ i, Odd (W c (T i))) (z : ℕ) :
    ∃ U : Fans n k, Fixed U d ∧ (∀ i, ¬Exceptional c (U i)) ∧
      ¬IsHalfConnected (assembled (k+1) c f T U) ∧
      connectingCount (assembled (k+1) c f T U) ≡ 2*z [MOD 2^(k+1)] := by
  suffices ∃ U : Fans n k, Fixed U d ∧ (∀ i, ¬Exceptional c (U i)) ∧
      connectingCount (assembled (k+1) c f T U) ≡ 2*z [MOD 2^(k+1)] by
    obtain ⟨U,hu,hn,he⟩ := this
    refine ⟨U,hu,hn,?_,he⟩
    intro hc
    obtain ⟨i,hi⟩ := need_exception o h hf hb (by omega) T ht U
      (fun i => (hu i).symm ▸ (show 3 ≤ d by omega)) hc
    exact hn i hi
  by_cases hz : 2^k ∣ z
  · obtain ⟨S,t,hs,hw,ho⟩ := twice_odd h hd h4
    let U : Fans n k := fun _ => S
    have hn : ¬Exceptional c S := by
      rw [← four_iff c S (by omega), hw]
      rw [Nat.odd_iff] at ho
      omega
    refine ⟨U,fun _ => hs,fun _ => hn,?_⟩
    have hg : 2^k ∣ mass c U := by
      simp only [mass,U,hw,prod_const,card_univ,Fintype.card_fin]
      exact pow_dvd_pow_of_dvd (dvd_mul_right _ _) _
    apply (three o h hf hb (stack T U)).trans
    rw [pow_succ' 2 k]
    apply Nat.ModEq.mul_left' 2
    apply Nat.ModEq.trans _ (Nat.modEq_zero_iff_dvd.mpr hz).symm
    rw [Nat.modEq_zero_iff_dvd]
    rw [stack_prod T U (weight (Setoid.ker c))]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hg _) _
  obtain ⟨U,hu,he⟩ := all_even o h hf hb hd h4 (by omega) T ht z
  refine ⟨U,hu,?_,he⟩
  intro i hi
  have hh := special_div o h hf hb T U i hi (by rw [hu];exact hk)
  have hv := (Nat.pow_dvd_pow 2 (show k+1≤2*(k+1) by omega)).trans hh
  have hx := Nat.modEq_zero_iff_dvd.mp (he.symm.trans (Nat.modEq_zero_iff_dvd.mpr hv))
  rw [pow_succ' 2 k,Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at hx
  exact hz hx

#print axioms big_graph
#print axioms need_exception
#print axioms regular_words
end OMA.S_half_connected_spanning_subgraphs.Tests
