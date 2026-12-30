import FrontierProduct

/-! A frontier can be expanded at any crossing edge. At closure we
keep the contribution of the unused graph on the unserved vertices. -/
namespace OMA.S_half_connected_spanning_subgraphs.Frontier
open SimpleGraph Join Join.Rails Finset Tune
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {U : Finset (Fin n)} {x y : Fin n}

lemma open_or_shut (hx : x∉U) (hy : y∈U) (hn : ¬ G.Adj x y) :
    Z (G ⊔ link x y) (U : Set (Fin n))ᶜ =
      Z G (↑(U.erase y) : Set (Fin n))ᶜ + Z G (U : Set (Fin n))ᶜ := by
  have h0 : x∈(U : Set (Fin n))ᶜ := hx
  have h1 : x≠y := fun he => hx (he.symm ▸ hy)
  have he : insert y (U : Set (Fin n))ᶜ=(↑(U.erase y) : Set (Fin n))ᶜ := by
    ext i
    simp only [Set.mem_insert_iff,Set.mem_compl_iff,mem_coe,mem_erase]
    tauto
  rw [root_edge h0 h1 hn,he]

lemma no_front (hu : U.Nonempty) (h : ∀ x∉U, ∀ y∈U, ¬G.Adj x y) :
    Z G (U : Set (Fin n))ᶜ=0 := by
  unfold Z ways
  rw [Set.ncard_eq_zero (Set.toFinite _)]
  apply Set.eq_empty_of_forall_notMem
  rintro F ⟨hf,hs⟩
  obtain ⟨v,hv⟩ := hu
  obtain ⟨z,hz,he⟩ := hs v
  have step (i j) (e : F.Adj i j) : i∈U ↔ j∈U := by
    constructor
    · intro hi
      by_contra hj
      exact h j hj i hi (hf e).symm
    intro hj
    by_contra hi
    exact h i hi j hj (hf e)
  exact hz ((walk_pass _ step he).mpr hv)

lemma no_front_load (h : ∀ x∉U, ∀ y∈U, ¬G.Adj x y) :
    load (interior G U) U = load G U := by
  apply prod_congr rfl
  intro i hi
  have he : (interior G U).neighborFinset i=G.neighborFinset i := by
    ext j
    rw [mem_neighborFinset,mem_neighborFinset]
    exact ⟨fun e => e.1,fun e => ⟨e,hi,Classical.byContradiction fun hj => h j hj i hi e.symm⟩⟩
  rw [val_eq (interior G U) i,val_eq G i,← card_neighborFinset_eq_degree,he,card_neighborFinset_eq_degree]

theorem rooted (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :
    (Z G (U : Set (Fin n))ᶜ:ℝ) + correction G U ≤ cap G U := by
  induction G using WellFounded.induction
    (measure (fun H : SimpleGraph (Fin n) => H.edgeSet.ncard)).wf generalizing U with
  | h G ih =>
    by_cases he : ∃ x∉U, ∃ y∈U, G.Adj x y
    · obtain ⟨x,hx,y,hy,e⟩ := he
      obtain ⟨H,hn,eq,lt⟩ := trim e
      have h1 := ih H lt U
      have h2 := ih H lt (U.erase y)
      have h3 := correction_nn H (U.erase y)
      have hc : correction (H ⊔ link x y) U = correction H U := by
        unfold correction;rw [same_inside hx]
      rw [← eq,open_or_shut hx hy hn,hc,frontier_step hx hy hn,Nat.cast_add]
      linarith only [h1,h2,h3]
    push Not at he
    by_cases hu : U.Nonempty
    · rw [no_front hu he,Nat.cast_zero,zero_add,correction,if_pos hu,cap,cap,no_front_load he]
      have hi : interior G U ≤ G := fun _ _ e => e.1
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (Set.ncard_le_ncard (edgeSet_mono hi))) (load_nn _ _)
    rw [correction,if_neg hu,add_zero,cap,not_nonempty_iff_eq_empty.mp hu]
    have h0 : Z G (↑(∅ : Finset (Fin n)) : Set (Fin n))ᶜ ≤ 2^G.edgeSet.ncard := by
      rw [← all_count]
      exact Set.ncard_le_ncard (fun _ h => h.1)
    simp only [load,prod_empty,mul_one]
    exact_mod_cast h0

theorem one_root (G : SimpleGraph (Fin n)) (r : Fin n) :
    (connectingCount G:ℝ)+correction G (univ.erase r) ≤ cap G (univ.erase r) := by
  have hh := rooted G (univ.erase r)
  have he : (↑(univ.erase r) : Set (Fin n))ᶜ={r} := by ext; simp
  rwa [he,Join.Rails.singleton] at hh

theorem half_product (h : IsHalfConnected G) (r : Fin n) :
    1/2 ≤ ∏ i ∈ univ.erase r, keep (G.degree i) := by
  have hh := one_root G r
  have h' : 2*(connectingCount G:ℝ)=2^G.edgeSet.ncard := by
    unfold IsHalfConnected at h;exact_mod_cast h
  unfold cap at hh
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2^G.edgeSet.ncard by positivity)
  change (2:ℝ)^G.edgeSet.ncard * (1/2) ≤ 2^G.edgeSet.ncard * load G (univ.erase r)
  linarith only [h',hh,correction_nn G (univ.erase r)]

#print axioms rooted
#print axioms one_root
#print axioms half_product
end OMA.S_half_connected_spanning_subgraphs.Frontier
