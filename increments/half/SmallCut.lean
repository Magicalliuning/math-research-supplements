import FailedCut

/-! The half condition forces a cheap refinement of any non-discrete
partition. The bound is independent of the order of the graph. -/
namespace OMA.S_half_connected_spanning_subgraphs.Cuts
open SimpleGraph Finset FairStates
open scoped Classical
variable {n r : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n}

theorem small_cut (hg : IsHalfConnected G) (h : Limit G r) (hr : 0<r)
    (c : Fin n → ℕ) (hne : x≠y) (he : c x=c y) :
    ∃ X, splits c X ∧ width G X < depth r (outer G c).edgeSet.ncard := by
  let m := (outer G c).edgeSet.ncard
  let T := (univ : Finset (Fin n)).powerset.filter (fun X => depth r m ≤ width G X)
  let P := fun F => ∃ X ∈ T, missed X F
  have hp : pr G P ≤ 1/2^(m+2) := by
    apply (union_bound G T missed).trans
    simp only [missed_prob]
    exact tail h hr m
  by_contra! hn
  have hw : pr G (repaired c) ≤ pr G (fun F => F.Connected ∨ P F) := by
    apply pr_mono
    intro F _ hf
    by_cases hc : F.Connected
    · exact .inl hc
    obtain ⟨X,hx,hm⟩ := splits_missed c hf hc
    exact .inr ⟨X,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hn X hx⟩,hm⟩
  have gap : (1/2:ℝ) + 1/2^(m+1) ≤ 1/2 + 1/2^(m+2) :=
    (repair_gap hg c hne he).trans (hw.trans ((FairStates.union _ _ _).trans
      (add_le_add ((half G).mp hg).le hp)))
  have hs : (2:ℝ)^(m+1) < 2^(m+2) := by
    rw [pow_succ (2:ℝ) (m+1)]
    linarith only [show 0 < (2:ℝ)^(m+1) by positivity]
  exact (not_lt_of_ge (le_of_add_le_add_left gap)) (one_div_lt_one_div_of_lt (by positivity) hs)

def labels (c : Fin n → ℕ) := univ.image c

def refineAt (c : Fin n → ℕ) (X : Finset (Fin n)) (i : Fin n) :=
  2*c i + if i ∈ X then 0 else 1

lemma down (c : Fin n → ℕ) (X : Finset (Fin n)) (i : Fin n) :
    refineAt c X i / 2 = c i := by
  unfold refineAt
  split <;> omega

lemma grows {c : Fin n → ℕ} {X : Finset (Fin n)} (h : splits c X) :
    (labels c).card < (labels (refineAt c X)).card := by
  let A := labels (refineAt c X)
  have he : A.image (fun i => i/2)=labels c := by
    unfold A labels
    rw [image_image]
    simp only [Function.comp_def,down]
  rw [← he]
  apply lt_of_le_of_ne card_image_le
  intro hn
  obtain ⟨i,hi,j,hj,eq⟩ := h
  have hx := card_image_iff.mp hn
    (show refineAt c X i ∈ A from mem_image_of_mem _ (mem_univ i))
    (show refineAt c X j ∈ A from mem_image_of_mem _ (mem_univ j))
    (by rw [down,down,eq])
  unfold refineAt at hx
  rw [if_pos hi,if_neg hj] at hx
  omega

lemma growth_cost (G : SimpleGraph (Fin n)) (c : Fin n → ℕ) (X : Finset (Fin n)) :
    (outer G (refineAt c X)).edgeSet.ncard ≤ (outer G c).edgeSet.ncard + width G X := by
  let U := (crossing G X).image (fun z => s(z.1,z.2))
  have hu : (U : Set (Sym2 (Fin n))).ncard ≤ width G X := by
    rw [Set.ncard_coe_finset,← pair_size]
    exact card_image_le
  have hh : (outer G (refineAt c X)).edgeSet ⊆ (outer G c).edgeSet ∪ (U : Set (Sym2 (Fin n))) := by
    intro e
    induction e using Sym2.inductionOn with
    | _ i j =>
      intro hv
      have h := (mem_edgeSet _).mp hv
      by_cases he : c i=c j
      · right
        have hn : refineAt c X i ≠ refineAt c X j := h.2
        unfold refineAt at hn
        by_cases hi : i ∈ X
        · have hj : j∉X := fun hj => hn (by rw [if_pos hi,if_pos hj,he])
          exact mem_image.mpr ⟨⟨i,j⟩,pair_mem.mpr ⟨hi,hj,h.1⟩,rfl⟩
        have hj : j∈X := by
          by_contra hh
          exact hn (by rw [if_neg hi,if_neg hh,he])
        exact mem_image.mpr ⟨⟨j,i⟩,pair_mem.mpr ⟨hj,hi,h.1.symm⟩,Sym2.eq_swap⟩
      exact Or.inl ((mem_edgeSet _).mpr ⟨h.1,he⟩)
  exact (Set.ncard_le_ncard hh).trans ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left hu _))

def budget (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => budget r t + depth r (budget r t)

theorem cheap_partition (hg : IsHalfConnected G) (h : Limit G r) (hr : 0<r) (t : ℕ) (ht : t ≤ n) :
    ∃ c : Fin n → ℕ, t ≤ (labels c).card ∧ (outer G c).edgeSet.ncard ≤ budget r t := by
  induction t with
  | zero =>
    refine ⟨fun _ => 0,Nat.zero_le _,?_⟩
    have he : outer G (fun _ => 0) = ⊥ := by
      apply bot_unique
      intro i j e
      exact (e.2 rfl).elim
    simp [he,budget]
  | succ t ih =>
    obtain ⟨c,hc,hm⟩ := ih (by omega)
    rw [budget]
    by_cases h' : t+1 ≤ (labels c).card
    · exact ⟨c,h',hm.trans (Nat.le_add_right _ _)⟩
    have hy : (labels c).card < (univ : Finset (Fin n)).card := by
      rw [card_univ,Fintype.card_fin];omega
    obtain ⟨x,_,y,_,hne,e⟩ := exists_ne_map_eq_of_card_image_lt hy
    obtain ⟨X,hs,hd⟩ := small_cut hg h hr c hne e
    refine ⟨refineAt c X,lt_of_le_of_lt hc (grows hs),(growth_cost G c X).trans ?_⟩
    unfold depth at *
    omega

#print axioms small_cut
#print axioms grows
#print axioms growth_cost
#print axioms cheap_partition
end OMA.S_half_connected_spanning_subgraphs.Cuts
