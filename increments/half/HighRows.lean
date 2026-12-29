import Reindex

/-! The independent set can be prescribed in size, and every chosen
vertex can exceed an arbitrary prescribed minimum degree. -/
namespace OMA.S_half_connected_spanning_subgraphs.Decompose
open SimpleGraph Finset Stars Cuts FairStates Tune
open scoped Classical
variable {n N k d : ℕ} {G : SimpleGraph (Fin N)} {I : Finset (Fin N)}

lemma relabel_degree (G : SimpleGraph (Fin N)) (e : Fin n ≃ Fin N) (x : Fin n) :
    (G.comap e).degree x = G.degree (e x) := by
  have h : ((G.comap e).neighborFinset x).image e = G.neighborFinset (e x) := by
    ext i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [mem_image,mem_neighborFinset]
    constructor
    · rintro ⟨i,hi,hj⟩
      have he := e.injective hj
      subst j
      exact (mem_neighborFinset (G.comap e) x i).mp hi
    exact fun h => ⟨j,(mem_neighborFinset _ _ _).mpr h,rfl⟩
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree,← h,
    card_image_of_injective _ e.injective]

lemma few_low (hn : 2≤N) (hg : IsHalfConnected G) (hi : Stable G I) (d : ℕ) :
    (I.filter (fun x => G.degree x ≤ d)).card < 2*2^d := by
  by_contra! h
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq h
  let e := (equivFinOfCardEq hs).symm
  let v := fun i => (e i).val
  have hi' (i) := (mem_filter.mp (hS (e i).property)).1
  have hv : Function.Injective v := fun i j he => e.injective (Subtype.ext he)
  have had (i j) : ¬G.Adj (v i) (v j) := hi _ (hi' i) _ (hi' j)
  have hl : rel G ≤ pr G (fun F => ∀ i, Live G (v i) F) := by
    apply pr_mono
    intro F hf hc i
    let y : Fin N := if (v i).val=0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have hne : v i≠y := by
      intro he
      have hh := congrArg Fin.val he
      unfold y at hh
      split at hh <;> simp only at hh <;> omega
    exact live_of_connected hf hc hne
  rw [independent_row v hv had,(half G).mp hg] at hl
  have h1 : (∏ i, keep (G.degree (v i))) ≤ keep d^(2*2^d) := by
    have hh : keep d^(2*2^d) = ∏ _ : Fin (2*2^d), keep d := by simp
    rw [hh]
    apply prod_le_prod (fun _ _ => keep_ge _)
    intro i _
    exact sub_le_sub_left (step_mono ((mem_filter.mp (hS (e i).property)).2)) _
  have h2 : (1/2:ℝ) ≤ 1/3 := hl.trans (h1.trans (initial d))
  norm_num at h2

theorem big_stable (h : {n : ℕ | ∃ H : SimpleGraph (Fin n), IsHalfConnected H}.Infinite)
    (k d : ℕ) :
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (I : Finset (Fin N)), k < N ∧ I.card=k ∧
      IsHalfConnected G ∧ Stable G I ∧ ∀ x ∈ I, d < G.degree x := by
  obtain ⟨N,G,I,hg,hi,hl⟩ := unbounded_stable_iff.mp h (k+2*2^d+1)
  have hn := card_le_univ I
  rw [Fintype.card_fin] at hn
  have hm := few_low (by omega) hg hi d
  have hp := card_filter_add_card_filter_not (s:=I) (fun x => G.degree x ≤ d)
  obtain ⟨U,hu,hk⟩ := exists_subset_card_eq
    (show k ≤ (I.filter (fun x => ¬G.degree x ≤ d)).card by omega)
  exact ⟨N,G,U,by omega,hk,hg,fun _ hx _ hy => hi _ (mem_filter.mp (hu hx)).1 _
    (mem_filter.mp (hu hy)).1,fun x hx => lt_of_not_ge (mem_filter.mp (hu hx)).2⟩

theorem large_rows (h : {n : ℕ | ∃ H : SimpleGraph (Fin n), IsHalfConnected H}.Infinite)
    (k d : ℕ) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (S : Fans n k),
    0<n ∧ (∀ i, d < (S i).card) ∧ IsHalfConnected (Stars.attach H S) := by
  obtain ⟨N,G,I,hn,hi,hg,hs,hd⟩ := big_stable h k d
  obtain ⟨e,he⟩ := order_set I hi
  let F := G.comap e
  have hh : ∀ i j, ¬ F.Adj (tip (N-k) k i) (tip (N-k) k j) :=
    fun i j => hs _ (he i) _ (he j)
  refine ⟨N-k,core F,rows F,by omega,?_,?_⟩
  · intro i
    rw [← degree_tip (core F) (rows F) i,reconstruct F hh]
    exact (hd _ (he i)).trans_eq (relabel_degree G e _).symm
  rw [reconstruct F hh]
  exact (relabel_half G e).mpr hg

#print axioms relabel_degree
#print axioms few_low
#print axioms big_stable
#print axioms large_rows
end OMA.S_half_connected_spanning_subgraphs.Decompose
