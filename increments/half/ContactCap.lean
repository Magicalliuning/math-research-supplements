import Representatives

/-! A maximum independent set cannot have a vertex contacting too
many different complementary components if the removable sets are small. -/
namespace OMA.S_half_connected_spanning_subgraphs.Retain
open SimpleGraph Finset Cuts
open scoped Classical
variable {n r : ℕ} {G : SimpleGraph (Fin n)} {A U : Finset (Fin n)}

lemma stable_union {V : Finset (Fin n)} (hu : Stable G U) (hv : Stable G V)
    (hc : ∀ x ∈ U, ∀ y ∈ V, ¬G.Adj x y) : Stable G (U ∪ V) := by
  intro x hx y hy e
  rcases mem_union.mp hx with hx'|hx' <;> rcases mem_union.mp hy with hy'|hy'
  · exact hu _ hx' _ hy' e
  · exact hc _ hx' _ hy' e
  · exact hc _ hy' _ hx' e.symm
  exact hv _ hx' _ hy' e

theorem contact_cap (hg : G.Connected) (hcap : Cap G r)
    (hs : Stable G A) (ha : ∃ x, x ∉ A) (hm : Limit G A.card)
    (hu : Spread G A A U) (x : Fin n) (hx : x∈A) :
    (contacts G A U x).card ≤ r+1 := by
  obtain ⟨V,hv,hc⟩ := representatives hg hcap hs ha _ (erase_subset x A)
  let F := rest G (A.erase x)
  let P := V.filter (fun v => ¬F.Reachable x v)
  let Q := V.filter (fun v => F.Reachable x v)
  let T := contacts G A U x
  have ht (y) (hy : y∈T) : F.Reachable x y := reached_after (mem_filter.mp hy).2
  have hq : Q.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi',h1⟩ := mem_filter.mp hi
    obtain ⟨hj',h2⟩ := mem_filter.mp hj
    exact hv.2 i hi' j hj' (h1.symm.trans h2)
  have hsize : Q.card+P.card=V.card := card_filter_add_card_filter_not (fun v => F.Reachable x v)
  have hd : Disjoint T P :=
    disjoint_left.mpr fun y hy hp => (mem_filter.mp hp).2 (ht y hy)
  have st : Stable G T := restricted (spread_stable hu (Subset.refl _)) (filter_subset _ _)
  have sp : Stable G P := restricted (spread_stable hv (erase_subset _ _)) (filter_subset _ _)
  have su : Stable G (T ∪ P) := by
    apply stable_union st sp
    intro i hi j hj e
    have h1 := hu.1 i (mem_filter.mp hi).1
    have h2 := hv.1 j (mem_filter.mp hj).1
    have he : F.Adj i j := ⟨e,fun ha => h1 (mem_erase.mp ha).2,fun ha => h2 (mem_erase.mp ha).2⟩
    exact (mem_filter.mp hj).2 ((ht i hi).trans he.reachable)
  have hn := hm _ su
  rw [card_union_of_disjoint hd] at hn
  have := card_erase_add_one hx
  change T.card ≤ _
  omega

noncomputable def sources (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (u : Fin n) :=
  A.filter (fun x => touches G A x u)

lemma touch_sum (G : SimpleGraph (Fin n)) (A U : Finset (Fin n)) :
    ∑ u ∈ U, (sources G A u).card = ∑ x ∈ A, (contacts G A U x).card := by
  have he : ∑ u ∈ U, (sources G A u).card =
      ∑ u ∈ U, ∑ x ∈ A, if touches G A x u then (1:ℕ) else 0 := by
    simp only [sources,sum_boole,Nat.cast_id]
  rw [he,sum_comm]
  simp only [contacts,sum_boole,Nat.cast_id]

theorem heavy_sources (hg : G.Connected) (hcap : Cap G r)
    (hs : Stable G A) (ha : ∃ x, x ∉ A) (hm : Limit G A.card)
    (hu : Spread G A A U) :
    2*(U.filter (fun u => 2*(r+1) ≤ (sources G A u).card)).card ≤ A.card := by
  let W := U.filter (fun u => 2*(r+1) ≤ (sources G A u).card)
  have hv : W.card * (2*(r+1)) ≤ ∑ u ∈ W, (sources G A u).card :=
    card_nsmul_le_sum W _ _ (fun u h => (mem_filter.mp h).2)
  have h1 : (∑ u ∈ W, (sources G A u).card) ≤ ∑ u ∈ U, (sources G A u).card :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  rw [touch_sum G A U] at h1
  have h2 : (∑ x ∈ A, (contacts G A U x).card) ≤ A.card*(r+1) :=
    sum_le_card_nsmul _ _ _ (contact_cap hg hcap hs ha hm hu)
  have hh := hv.trans (h1.trans h2)
  rw [← mul_assoc,mul_comm W.card] at hh
  exact Nat.le_of_mul_le_mul_right hh (Nat.succ_pos _)

#print axioms contact_cap
#print axioms heavy_sources
end OMA.S_half_connected_spanning_subgraphs.Retain
