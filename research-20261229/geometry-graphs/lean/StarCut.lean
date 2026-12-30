import StarRescue

/-! A necessary cut condition for two exact half-counts separated by
the addition of a vertex. All old edges stay unchanged. -/
noncomputable section
open SimpleGraph Finset BitEntropy FairCube
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
variable {n : ℕ} {G : Graph n} {A B : Finset (Fin n)} {X D : Edges n} {u v : Fin n}

lemma blocks_served (hs : serves (g X) B) : (regions X).card ≤ B.card := by
  have h : regions X ⊆ B.image (fun i => side i (g X)) := by
    intro S hS
    obtain ⟨i,rfl⟩ := from_region hS
    obtain ⟨j,hj,hr⟩ := hs i
    exact mem_image.mpr ⟨j,hj,region_eq.mpr hr⟩
  exact (card_le_card h).trans card_image_le

lemma small_star (s : Fin n) (hd : A.card ≤ 2) (X : Edges n) :
    rescue A X ≤ if two s (g X) then (1:ℝ) else 0 := by
  by_cases hc : success X
  · rw [rescue,if_pos hc]
    split <;> norm_num
  have hm : 1 < components X := lt_of_not_ge (mt (one_region s X).mp hc)
  have hp : 1 < (regions X).card := by unfold components at hm; exact_mod_cast hm
  have hh (B : Finset (Fin n)) (hb : B ∈ options A X) :
      B = A ∧ (regions X).card ≤ 2 := by
    obtain ⟨ha,hs⟩ := mem_filter.mp hb
    have hb' := mem_powerset.mp ha
    have hb'' := blocks_served hs
    have hle := card_le_card hb'
    exact ⟨eq_of_subset_of_card_le hb' (by omega),by omega⟩
  rw [rescue,if_neg hc]
  rcases (options A X).eq_empty_or_nonempty with h|⟨B,hb⟩
  · rw [h,card_empty,Nat.cast_zero]
    split <;> norm_num
  rw [if_pos ((two_regions s X).mp ⟨hm,by
    unfold components
    norm_num
    exact (hh B hb).2⟩)]
  have hle : (options A X).card ≤ 1 :=
    card_le_one_iff.mpr fun hu hv => (hh _ hu).1.trans (hh _ hv).1.symm
  exact_mod_cast hle

theorem star_degree (hn : 3 ≤ n) (h : IsHalfConnected G)
    (hA : IsHalfConnected (addVertex G A)) : 3 ≤ A.card := by
  let s : Fin n := ⟨0,by omega⟩
  by_contra! hh
  have hu : cnt G.edgeSet.toFinset ∅ success ≤
      cnt G.edgeSet.toFinset ∅ (fun X => two s (g X)) := by
    rw [← (star_iff h s A).mp hA,sum_cells]
    exact sum_le_sum fun X _ => by rw [empty_union]; exact small_star s (by omega) X
  rw [success_count,count_graph G (two s)] at hu
  have hu' : connectingCount G ≤ (allTwo G s).ncard := by
    unfold allTwo
    exact_mod_cast hu
  have hlt := half_two h hn s
  unfold IsHalfConnected at h
  omega

lemma star_connected_price (h : IsHalfConnected G) (hA : IsHalfConnected (addVertex G A))
    (hu : u ∈ A) (hv : v ∈ A) :
    ((2:ℝ)^(A.card-1)-1)*cnt G.edgeSet.toFinset ∅ (sep u v) ≤
      cnt G.edgeSet.toFinset ∅ success :=
  star_price h hA _ u (fun _ hs => ⟨u,hu,v,hv,hs⟩)

theorem star_cut (hn : 3 ≤ n) (h : IsHalfConnected G) (hA : IsHalfConnected (addVertex G A))
    (hu : u ∈ A) (hv : v ∈ A) (hd : D ⊆ G.edgeSet.toFinset)
    (hs : ¬(g (G.edgeSet.toFinset \ D)).Reachable u v) :
    A.card ≤ D.card := by
  have hc : (g G.edgeSet.toFinset).Connected := by simpa [g] using half_conn h
  have ht := star_degree hn h hA
  have hp := star_connected_price h hA hu hv
  have hpos : 0 < cnt G.edgeSet.toFinset ∅ success := by
    rw [success_count]
    exact connected_count_pos (half_conn h)
  have h₁ := separator_ratio hd hs
  have h₂ : 0 < cnt G.edgeSet.toFinset ∅ (sep u v) := by
    have hu' := lt_of_lt_of_le hpos h₁
    exact pos_of_mul_pos_right hu' (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
  have hle : A.card-1 ≤ D.card := by
    have hw := le_of_mul_le_mul_right (hp.trans h₁) h₂
    exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp (by linarith only [hw])
  have hlt := separator_strict hc hd (by omega) hs
  by_contra! hn'
  rw [show A.card-1 = D.card by omega] at hp
  exact (not_lt_of_ge hp) hlt

#print axioms star_degree
#print axioms star_cut
end OMA.S_half_connected_spanning_subgraphs.CutFlower
