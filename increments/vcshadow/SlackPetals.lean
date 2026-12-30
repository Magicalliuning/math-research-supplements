import SinglePetals

/-!
# A cardinal threshold for unit petals with either orientation
The bound is expressed using the number of points in excess of the
number of rows. The rank of the antichain is unrestricted.
-/
namespace VCShadow.Columns
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {Q : Finset α} {s r : ℕ}

theorem large_fiber {G : Finset (Finset α)}
    (hv : G.vcDim ≤ 1) (Q : Finset α)
    (hk : (r-1)*(Q.card+1) < G.card) :
    ∃ H ⊆ G, H.card = r ∧ ∀ A ∈ H, ∀ B ∈ H, A ∩ Q = B ∩ Q := by
  classical
  let traces := G.image fun A => A ∩ Q
  let cls := fun T => G.filter fun A => A ∩ Q = T
  have hex : ∃ T ∈ traces, r ≤ (cls T).card := by
    by_contra! hn
    have hs : G ⊆ traces.biUnion cls := by
      intro A ha
      exact mem_biUnion.mpr ⟨A ∩ Q,mem_image_of_mem _ ha,mem_filter.mpr ⟨ha,rfl⟩⟩
    have h1 : G.card ≤ ∑ _T ∈ traces, (r-1) := by
      refine (card_le_card hs).trans (card_biUnion_le.trans (sum_le_sum ?_))
      intro T ht
      have := hn T ht
      omega
    rw [sum_const,smul_eq_mul,mul_comm] at h1
    have h2 : traces.card ≤ Q.card+1 := (trace_count hv Q).trans (by omega)
    exact hk.not_ge (h1.trans (Nat.mul_le_mul_left _ h2))
  obtain ⟨T,hT,hk'⟩ := hex
  obtain ⟨H,_,hs,hc⟩ := exists_subsuperset_card_eq (empty_subset (cls T)) (by simp) hk'
  exact ⟨H,hs.trans (filter_subset _ _),hc,fun _ ha _ hb =>
    (mem_filter.mp (hs ha)).2.trans (mem_filter.mp (hs hb)).2.symm⟩

theorem slack_petals (hac : IsAC F) (hv : F.vcDim ≤ 1) (hs : ∀ A ∈ F, A ⊆ Q)
    (hslack : Q.card ≤ F.card+s) (hr : 2 ≤ r)
    (hbig : (r-1)*(2*s+3)+s+2 < F.card) :
    ∃ G ⊆ F, G.card = r ∧ SinglePetals G ∧ Clique G := by
  have hF : 2 ≤ F.card := by omega
  obtain ⟨R,hR⟩ := card_pos.mp (show 0 < F.card by omega)
  obtain ⟨B,hb⟩ := card_pos.mp (show 0 < (F.erase R).card by
    have := card_erase_add_one hR;omega)
  obtain ⟨hne,hB⟩ := mem_erase.mp hb
  obtain ⟨x,_⟩ := sdiff_nonempty.mpr (fun h => hne (hac _ hB _ hR h))
  let _inst : Nonempty α := ⟨x⟩
  obtain ⟨f,h⟩ := assign hac hv hR hs
  have h1 := h.many_leaves
  have h2 := h.small_rest
  have h3 : (leftover F R Q f).card+1 ≤ 2*s+3 := by omega
  have hl : Leaves F R f ⊆ F := (filter_subset _ _).trans (erase_subset _ _)
  have h4 := Nat.mul_le_mul_left (r-1) h3
  obtain ⟨G,hg,hc,htr⟩ := large_fiber (r := r) (subfamily_vc hv hl)
    (leftover F R Q f) (by omega)
  have hcl : Clique G := fun _ ha _ hb he =>
    h.one_step (hg ha) (hg hb) he (htr _ ha _ hb)
  exact ⟨G,hg.trans hl,hc,hcl.petals (hac.subfamily (hg.trans hl)) (by omega),hcl⟩

end VCShadow.Columns
#print axioms VCShadow.Columns.Assignment.many_leaves
#print axioms VCShadow.Columns.slack_petals
