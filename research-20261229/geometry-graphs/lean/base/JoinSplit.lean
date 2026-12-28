import JoinLink
import Mathlib.Tactic.Ring

/-! The split counts themselves multiply. No edge-count recurrence
or decision procedure for graph connectivity is needed. -/
open SimpleGraph
namespace OMA.S_half_connected_spanning_subgraphs.Join

variable {k l n : ℕ} {f : Fin k ↪ Fin n} {g : Fin l ↪ Fin n}
variable {a b : Fin k} {c d : Fin l} {H : SimpleGraph (Fin k)} {K : SimpleGraph (Fin l)}

private lemma map_link (H : SimpleGraph (Fin k)) (f : Fin k ↪ Fin n) (a b : Fin k) :
    (H ⊔ link a b).map f = H.map f ⊔ link (f a) (f b) := by
  ext i j
  rw [SimpleGraph.map_adj f,sup_adj,SimpleGraph.map_adj f]
  constructor
  · rintro ⟨x,y,h,rfl,rfl⟩
    rcases (sup_adj _ _ _ _).mp h with e|e
    · exact Or.inl ⟨x,y,e,rfl,rfl⟩
    · refine Or.inr ⟨f.injective.ne e.ne,?_⟩
      have hm : (x = a ∧ y = b) ∨ (y = a ∧ x = b) := e.2
      exact hm.imp (fun h => ⟨congrArg f h.1,congrArg f h.2⟩)
        (fun h => ⟨congrArg f h.1,congrArg f h.2⟩)
  · rintro (⟨x,y,e,rfl,rfl⟩|e)
    · exact ⟨x,y,Or.inl e,rfl,rfl⟩
    · have hm : (i = f a ∧ j = f b) ∨ (j = f a ∧ i = f b) := e.2
      rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨a,b,Or.inr (link_edge (fun h => e.ne (congrArg f h))),rfl,rfl⟩
      · exact ⟨b,a,Or.inr (link_edge (fun h => e.ne (congrArg f h.symm))).symm,rfl,rfl⟩

private lemma plus_wired (h : a ≠ b) (hn : ¬H.Adj a b) :
    (wired (H ⊔ link a b) a b).ncard = 2 * (wired H a b).ncard := by
  have hs := split_plus_connected (H ⊔ link a b) a b
  rw [split_links, more_links h hn] at hs
  have := split_plus_connected H a b
  omega

private lemma split_product_free (F : Frame f g a b c d) (h : a ≠ b)
    (hH : ¬H.Adj a b) (hK : ¬K.Adj c d) :
    (splitSet (H.map f ⊔ K.map g) (f a) (f b)).ncard =
      (splitSet H a b).ncard * (splitSet K c d).ncard := by
  have hg : ¬ (H.map f ⊔ K.map g).Adj (f a) (f b) := by
    rw [sup_adj, SimpleGraph.map_adj_apply,F.source,F.target, SimpleGraph.map_adj_apply]
    exact not_or.mpr ⟨hH,hK⟩
  have hi := joined_counts F (frame_disjoint F H hK)
  have hj := joined_counts F (frame_disjoint F (H ⊔ link a b) hK)
  rw [map_link, sup_right_comm, more_links (f.injective.ne h) hg, split_links,
    plus_wired h hH,mul_assoc] at hj
  have hs := split_plus_connected (H.map f ⊔ K.map g) (f a) (f b)
  omega

theorem split_product (F : Frame f g a b c d) (h : a ≠ b) (hK : ¬K.Adj c d) :
    (splitSet (H.map f ⊔ K.map g) (f a) (f b)).ncard =
      (splitSet H a b).ncard * (splitSet K c d).ncard := by
  by_cases hH : H.Adj a b
  · let A := H ⊓ (link a b)ᶜ
    have ha : ¬ A.Adj a b := fun he => he.2.2 (link_edge h)
    have hl : link a b ≤ H := by
      intro i j e
      have hm : (i = a ∧ j = b) ∨ (j = a ∧ i = b) := e.2
      rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hH
      · exact hH.symm
    have he : H = A ⊔ link a b := by
      unfold A
      rw [sup_inf_right, sup_eq_left.mpr hl]
      simp
    rw [he,map_link,sup_right_comm,split_links,split_links]
    exact split_product_free F h ha hK
  · exact split_product_free F h hH hK

#print axioms split_product

end OMA.S_half_connected_spanning_subgraphs.Join
