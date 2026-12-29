import SpareVertex

/-! The independence number is bounded by the size of a largest
nonseparating independent set and a low-degree independent-set bound. -/
namespace OMA.S_half_connected_spanning_subgraphs.Retain
open SimpleGraph Finset Cuts Decompose
open scoped Classical
variable {n r m : ℕ} {G : SimpleGraph (Fin n)} {A U : Finset (Fin n)}

theorem maximum_set (G : SimpleGraph (Fin n)) :
    ∃ A, Stable G A ∧ Limit G A.card := by
  let C := univ.filter (Stable G)
  have hc : ∅ ∈ C := by simp [C,Stable]
  obtain ⟨A,hA,hm⟩ := exists_max_image C Finset.card ⟨∅,hc⟩
  exact ⟨A,(mem_filter.mp hA).2,fun I hi => hm I (mem_filter.mpr ⟨mem_univ _,hi⟩)⟩

lemma outside (hg : G.Connected) (hn : 2 ≤ n) (hi : Stable G A) : ∃ i, i ∉ A := by
  by_contra! he
  let x : Fin n := ⟨0,by omega⟩
  let y : Fin n := ⟨1,by omega⟩
  have hn' : x≠y := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  have hh := stable_reach G (fun i => x=i) (fun i j e => (hi i (he i) j (he j) e).elim)
    (hg x y)
  exact hn' (hh.mp rfl)

lemma cover_count (G : SimpleGraph (Fin n)) (A U : Finset (Fin n)) (r : ℕ) :
    U.card ≤ (U.filter (fun i => ¬Complete G A i)).card +
      (U.filter (fun i => 2*(r+1) ≤ (sources G A i).card)).card +
      (U.filter (fun i => G.degree i ≤ 4*(r+1))).card +
      (U.filter (Ready G A r)).card := by
  let a := U.filter (fun i => ¬Complete G A i)
  let b := U.filter (fun i => 2*(r+1) ≤ (sources G A i).card)
  let c := U.filter (fun i => G.degree i ≤ 4*(r+1))
  let d := U.filter (Ready G A r)
  have hs : U ⊆ a ∪ b ∪ c ∪ d := by
    intro i hi
    by_cases ha : Complete G A i
    · by_cases hb : 2*(r+1) ≤ (sources G A i).card
      · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_union.mpr
          (.inr (mem_filter.mpr ⟨hi,hb⟩))))))
      by_cases hc : G.degree i ≤ 4*(r+1)
      · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨hi,hc⟩))))
      exact mem_union.mpr (.inr (mem_filter.mpr ⟨hi,ha,lt_of_not_ge hb,lt_of_not_ge hc⟩))
    exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_union.mpr
      (.inl (mem_filter.mpr ⟨hi,ha⟩))))))
  have h1 := card_union_le a b
  have h2 := card_union_le (a ∪ b) c
  have h3 := card_union_le (a ∪ b ∪ c) d
  change U.card ≤ a.card+b.card+c.card+d.card
  have := card_le_card hs
  omega

theorem alpha_bound (hg : G.Connected) (hn : 2 ≤ n) (hc : Cap G r)
    (hl : ∀ J, Stable G J → (J.filter (fun i => G.degree i ≤ 4*(r+1))).card ≤ m) :
    Limit G (6*r+2*m) := by
  obtain ⟨A,hs,hm⟩ := maximum_set G
  have ha := outside hg hn hs
  obtain ⟨U,hu,hsize⟩ := representatives hg hc hs ha A (Subset.refl _)
  have h1 := few_incomplete hm hu
  have h2 := heavy_sources hg hc hs ha hm hu
  have h3 := hl U (spread_stable hu (Subset.refl _))
  let T := U.filter (Ready G A r)
  have hT : Spread G A A T :=
    ⟨fun _ h => hu.1 _ (mem_filter.mp h).1,fun _ h _ h' =>
      hu.2 _ (mem_filter.mp h).1 _ (mem_filter.mp h').1⟩
  have h4 := ready_cap hg hc hT (fun _ h => (mem_filter.mp h).2)
  have h5 := cover_count G A U r
  unfold T at h4
  intro J hJ
  have hh := hm J hJ
  omega

def alphaCap (r : ℕ) := 6*r + 2*(2*2^(4*(r+1)))

theorem half_limit (hh : IsHalfConnected G) (hn : 2 ≤ n) (hc : Cap G r) :
    Limit G (alphaCap r) := by
  exact alpha_bound (connected_of_half hh) hn hc (m:=2*2^(4*(r+1)))
    (fun _ hj => (few_low hn hh hj _).le)

theorem unbounded_deletions :
    {n : ℕ | ∃ H : SimpleGraph (Fin n), IsHalfConnected H}.Infinite ↔
      ∀ r, ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (I : Finset (Fin n)),
        IsHalfConnected G ∧ Stable G I ∧ Joined G I ∧ r < I.card := by
  rw [unbounded_stable_iff]
  constructor
  · intro h r
    obtain ⟨n,G,J,hg,hj,hcard⟩ := h (alphaCap r+1)
    have hh := card_le_univ J
    rw [Fintype.card_fin] at hh
    by_contra! hn
    have hc : Cap G r := fun I hi he => hn n G I hg hi he
    have := half_limit hg (by omega) hc J hj
    omega
  intro h r
  obtain ⟨n,G,I,hg,hi,_,hh⟩ := h r
  exact ⟨n,G,I,hg,hi,hh⟩

#check alpha_bound
#check unbounded_deletions
#print axioms alpha_bound
#print axioms half_limit
#print axioms unbounded_deletions
end OMA.S_half_connected_spanning_subgraphs.Retain
