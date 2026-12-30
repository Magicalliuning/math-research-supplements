import UnitWindow

/-! Including the support of length one less than two whole columns.
A forced row removes the upper endpoint. The remaining weight is handled by a unit matching.
Written with OpenAI Codex.
-/
open Finset DenewadePair
namespace OMA.S_finance_monotone_count_vector_blocks

variable {n K m c H : ℕ} {y : ℕ → ℕ}

theorem initial_band (hy : ∀ i, i<K → y (i+1) ≤ y i)
    (hH : H ≤ K) (hp : 0<y H) (j b : ℕ) (hx : j+b ≤ H+1) :
    stretch j b ≤ countMultiset K y := by
  apply Multiset.le_iff_count.mpr
  intro v
  rw [stretch_count]
  split_ifs with hv
  · rw [Tagged.inventory_count y (by omega : v≤K)]
    have mono (l : ℕ) (h₁ : v ≤ l) (h₂ : l ≤ K) : y l ≤ y v := by
      induction l,h₁ using Nat.le_induction with
      | base => exact le_rfl
      | succ l _ ih => exact (hy l (by omega)).trans (ih (by omega))
    exact hp.trans_le (mono H (by omega) hH)
  · omega

private theorem extra_zero (hy : ∀ i, i<K → y (i+1) ≤ y i)
    (hc : K+1 < ∑ i ∈ range (K+1), y i) : 2 ≤ y 0 := by
  by_contra! h
  have mono (i : ℕ) (hl : i≤K) : y i ≤ 1 := by
    induction i with
    | zero => omega
    | succ i ih => exact (hy i (by omega)).trans (ih (by omega))
  have ht : ∑ i ∈ range (K+1), y i ≤ ∑ _i ∈ range (K+1), 1 :=
    sum_le_sum fun i hi => mono i (by have := mem_range.mp hi;omega)
  simp only [sum_const,card_range,smul_eq_mul,mul_one] at ht
  omega

theorem single_forced (hn : 2≤n) (hK : 1≤K) (hm : 1≤m)
    (hy : ∀ i, i<K → y (i+1) ≤ y i)
    (hc : ∑ i ∈ range (K+1), y i = n*m)
    (hs : ∑ i ∈ range (K+1), i*y i = K*m)
    (hpos : 0<y K) (hE : K+2=2*m) :
    Grouped n m K (countMultiset K y) := by
  obtain ⟨M,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  have he : K=2*M := by omega
  have hM : 0<M := by omega
  have hb := initial_band hy le_rfl hpos 0 (K+1) (by omega)
  obtain ⟨Z,hZ⟩ := exists_add_of_le hb
  obtain ⟨Y,z,rfl,hY⟩ := splitZeros Z
  rw [← cat 0 K 1,single,Nat.zero_add] at hZ
  have hz : 1 ≤ z := by
    have hl : K+1 < ∑ i ∈ range (K+1), y i := by
      rw [hc]
      nlinarith
    have hh := extra_zero hy hl
    have ht := congrArg (Multiset.count 0) hZ
    rw [Tagged.inventory_count y (by omega : 0 ≤ K),
      Multiset.count_add,Multiset.count_add,Multiset.count_add,
      stretch_count,Multiset.count_singleton,pad_eq,Multiset.count_replicate,
      Multiset.count_eq_zero.mpr (show 0 ∉ Y from fun h => lt_irrefl _ (hY _ h))] at ht
    split_ifs at ht <;> omega
  have hsize := congrArg Multiset.card hZ
  rw [Tagged.inventory_card,hc,Multiset.card_add,Multiset.card_add,stretch,
    seq_size,Multiset.card_singleton,Multiset.card_add,pad_eq,Multiset.card_replicate] at hsize
  have hsum := congrArg Multiset.sum hZ
  rw [Tagged.inventory_sum,hs,Multiset.sum_add,Multiset.sum_add,
    Multiset.sum_singleton,Multiset.sum_add,pad_eq,Multiset.sum_replicate,smul_eq_mul,
    Nat.mul_zero,add_zero,he,bandSum] at hsum
  have hyw : Y.sum=M := by
    rw [show 2*0+2*M-1=2*M-1 by omega,
      Nat.sub_mul,one_mul] at hsum
    have : M ≤ 2*M*M := by nlinarith
    rw [Nat.mul_succ] at hsum
    omega
  have hlen := positive_card _ hY
  have hz' : n-1 ≤ z := by
    by_cases h : n=2
    · omega
    · rw [Nat.mul_succ,he] at hsize
      have : 3*M ≤ n*M := Nat.mul_le_mul_right _ (by omega)
      omega
  let T := pad (n-1)+({K} : Bag)
  let X := Y+pad (z-(n-1))+stretch 0 K
  have ht : countMultiset K y = T+X := by
    rw [hZ]
    unfold T X
    conv_lhs => rw [show z=n-1+(z-(n-1)) by omega,← pad_add]
    ac_rfl
  have ht1 : T.card=n := by simp [T,pad_eq];omega
  have ht2 : T.sum=K := by simp [T,pad_eq]
  have hx1 : X.card=n*M := by
    have h := congrArg Multiset.card ht
    rw [Tagged.inventory_card,hc,Multiset.card_add,ht1,Nat.mul_succ] at h
    omega
  have hx2 : X.sum=K*M := by
    have h := congrArg Multiset.sum ht
    rw [Tagged.inventory_sum,hs,Multiset.sum_add,ht2,Nat.mul_succ] at h
    omega
  have hx3 : stretch 0 (2*M) ≤ X := by
    unfold X
    rw [he]
    exact le_add_self
  obtain ⟨s,hs₁,hs₂,hs₃⟩ := useBand hn hM hx1 hx2 hx3 (by omega)
  refine ⟨T ::ₘ s,by simp [hs₁],by simp [hs₂,ht],?_⟩
  intro b hb'
  rcases Multiset.mem_cons.mp hb' with rfl|h
  · exact ⟨ht1,ht2⟩
  exact hs₃ b h

theorem wide_support_solution (n K m c : ℕ) (hn : 2 ≤ n) (hK : 1 ≤ K)
    (hm : 1 ≤ m) (hkc : K ≤ c) (y : ℕ → ℕ)
    (hy : ∀ v, v < K → y (v + 1) ≤ y v)
    (hmass : ∑ v ∈ Finset.range (K + 1), y v = n * m)
    (hweight : ∑ v ∈ Finset.range (K + 1), v * y v = c * m)
    (h : ∃ H, H ≤ K ∧ 0<y H ∧ c+2*m ≤ 2*H+2) :
    ∃ blocks : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (blocks i)) ∧
      ∑ i, blocks i = countMultiset K y := by
  obtain ⟨H,hH,hp,hc⟩ := h
  apply realize
  by_cases he : 2*m ≤ H+1
  · apply useBand (j:=H+1-2*m) hn hm
    · rw [Tagged.inventory_card,hmass]
    · rw [Tagged.inventory_sum,hweight]
    · exact initial_band hy hH hp _ _ (by omega)
    · omega
  · have hHK : H=K := by omega
    have hkc' : c=K := by omega
    subst H c
    exact single_forced hn hK hm hy hmass hweight hp (by omega)

end OMA.S_finance_monotone_count_vector_blocks
