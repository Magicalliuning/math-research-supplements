import LowVertex

/-! Exact half connectivity and bounded independence number imply
bounded order. No regularity or connectivity assumption is added. -/
namespace OMA.S_half_connected_spanning_subgraphs.Cuts
open SimpleGraph Finset FairStates
open scoped Classical
variable {n r : ℕ} {G : SimpleGraph (Fin n)}

def radius (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => radius r k + r + 1 + 2*budget r (radius r k+r+1)

noncomputable def covered (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) :=
  I.biUnion (around G univ)

lemma around_degree (G : SimpleGraph (Fin n)) (x : Fin n) :
    (around G univ x).card=G.degree x+1 := by
  have he : neighbors G univ x = G.neighborFinset x := by
    ext y
    rw [mem_neighborFinset]
    simp [neighbors]
  rw [around_card,he,card_neighborFinset_eq_degree]

theorem select (hg : IsHalfConnected G) (h : Limit G r) (hr : 0<r) (k : ℕ) (hn : radius r k ≤ n) :
    ∃ I, Stable G I ∧ I.card=k ∧ (covered G I).card ≤ radius r k := by
  induction k with
  | zero => exact ⟨∅,by simp [Stable],rfl,by simp [covered]⟩
  | succ k ih =>
    rw [radius] at hn ⊢
    obtain ⟨I,hi,hk,hc⟩ := ih (by omega)
    obtain ⟨x,hx,hd⟩ := fresh_low hg h hr (covered G I) hc (by omega)
    have hnot : x ∉ I := fun hm => hx (mem_biUnion.mpr ⟨x,hm,mem_insert_self _ _⟩)
    have hne : ∀ y ∈ I, ¬G.Adj y x := fun y hy e =>
      hx (mem_biUnion.mpr ⟨y,hy,mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,e⟩)⟩)
    refine ⟨insert x I,insert_stable hi hne,by rw [card_insert_of_notMem hnot,hk],?_⟩
    unfold covered at hc ⊢
    rw [biUnion_insert]
    apply (card_union_le _ _).trans
    rw [around_degree]
    omega

theorem order_lt (hg : IsHalfConnected G) (h : Limit G r) (hr : 0<r) :
    n < radius r (r+1) := by
  by_contra! hn
  obtain ⟨I,hi,hk,_⟩ := select hg h hr (r+1) hn
  have := h I hi
  omega

theorem stable_large (hg : IsHalfConnected G) (hr : 0<r) (hn : radius r (r+1) ≤ n) :
    ∃ I, Stable G I ∧ r < I.card := by
  by_contra! h
  exact (not_lt_of_ge hn) (order_lt hg (fun I hi => h I hi) hr)

theorem bounded_orders (r : ℕ) (hr : 0<r) :
    {n : ℕ | ∃ G : SimpleGraph (Fin n), IsHalfConnected G ∧ Limit G r}.Finite := by
  refine (Set.finite_Iio (radius r (r+1))).subset ?_
  rintro n ⟨G,hg,h⟩
  exact order_lt hg h hr

theorem unbounded_stable_iff :
    {n : ℕ | ∃ G : SimpleGraph (Fin n), IsHalfConnected G}.Infinite ↔
    ∀ r : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (I : Finset (Fin n)),
      IsHalfConnected G ∧ Stable G I ∧ r < I.card := by
  constructor
  · intro hi r
    by_contra! hn
    apply hi
    refine (bounded_orders (r+1) (by omega)).subset ?_
    rintro n ⟨G,hg⟩
    refine ⟨G,hg,fun I hI => ?_⟩
    exact (hn n G I hg hI).trans (Nat.le_succ _)
  intro h hf
  obtain ⟨r,hr⟩ := hf.bddAbove
  obtain ⟨n,G,I,hg,_,hI⟩ := h r
  have hn := hr (show n ∈ {m : ℕ | ∃ H : SimpleGraph (Fin m), IsHalfConnected H} from ⟨G,hg⟩)
  have hh := card_le_univ I
  rw [Fintype.card_fin] at hh
  omega

#check order_lt
#check unbounded_stable_iff
#print axioms select
#print axioms order_lt
#print axioms stable_large
#print axioms bounded_orders
#print axioms unbounded_stable_iff
end OMA.S_half_connected_spanning_subgraphs.Cuts
