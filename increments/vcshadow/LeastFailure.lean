import DropCube

/-!
# Least counterexamples for the whole shadow conjecture

First minimize dimension, then the number of used points, then the
sum of all member sizes. The last parameter rules out any simultaneous
shortening at a single coordinate which preserves the VC bound.
-/
namespace VCShadow.Descent
open Finset Sections High
variable {α : Type*} [DecidableEq α] [Fintype α] {F G : Finset (Finset α)}
    {k d : ℕ} {x : α}

def Below (α : Type*) [DecidableEq α] (d : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k < d → SolvesAt α k

structure Least (d : ℕ) (F : Finset (Finset α)) : Prop extends High.Core d F where
  below : Below α d
  smaller : Smaller d F
  minimal : ∀ G : Finset (Finset α), ResidualFamily d G →
    (usedPoints G).card ≤ (usedPoints F).card → cost F ≤ cost G

omit [Fintype α] in
theorem support_sub (hs : G ⊆ F) : usedPoints G ⊆ usedPoints F := by
  intro i hi
  obtain ⟨A,ha,hia⟩ := mem_used.mp hi
  exact in_used (hs ha) hia

omit [Fintype α] [DecidableEq α] in
theorem cost_mono (hs : G ⊆ F) : cost G ≤ cost F :=
  sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)

theorem residual_below (hd : 1 ≤ d) (hne : G.Nonempty) (ha : IsAC G)
    (hv : G.vcDim ≤ d) (hl : Large d G) (hb : (shadow d G).card ≤ G.card)
    (hn : ¬ Layer d G) : ∃ H ⊆ G, ResidualFamily d H := by
  obtain ⟨H,hH,ht⟩ := exists_tight hd hne hl hb
  refine ⟨H,hH,ht.residual hd (ha.subfamily hH) (subfamily_vc hv hH)
    (hl.subfamily hH) ?_⟩
  rintro ⟨r,Q,hr,hq,he⟩
  exact hn ⟨r,Q,hr,hq,eq_of_layer_subset ha hv hr hq (he ▸ hH)⟩

theorem least_at_dimension (h : ResidualFamily d F) (hb : Below α d) :
    ∃ G : Finset (Finset α), Least d G := by
  classical
  let R := (univ : Finset (Finset (Finset α))).filter (ResidualFamily d)
  have hin (G : Finset (Finset α)) : G ∈ R ↔ ResidualFamily d G := by simp [R]
  obtain ⟨M,hM,hmin⟩ := R.exists_min_image (fun G => (usedPoints G).card)
    ⟨F,(hin F).mpr h⟩
  let B := R.filter fun G => (usedPoints G).card ≤ (usedPoints M).card
  obtain ⟨G,hG,hcost⟩ := B.exists_min_image cost ⟨M,mem_filter.mpr ⟨hM,le_rfl⟩⟩
  obtain ⟨hR,hGm⟩ := mem_filter.mp hG
  have hg := (hin G).mp hR
  have hs : Smaller d G := by
    intro k hk hkd K hsmall hn ha hv hl
    rcases hkd.eq_or_lt with rfl | hh
    · by_contra! hlt
      obtain ⟨L,hL,hl'⟩ := residual_below hk hn ha hv hl hlt.le
        (fun he => hlt.ne (layer_eq_card he).symm)
      have := hmin _ ((hin L).mpr hl')
      have := card_le_card (support_sub hL)
      omega
    exact (hb k hk hh K hn ha hv hl).1
  exact ⟨G,smaller_core hg hs,hb,hs,fun K hK hle =>
    hcost K (mem_filter.mpr ⟨(hin K).mpr hK,hle.trans hGm⟩)⟩

theorem Least.rise (h : Least d F) (hs : Selection F x G) :
    d < (lower F x G).vcDim := by
  have hd := le_trans (by decide : 1 ≤ 2) h.toResidualFamily.dimension
  have hcard := hs.count h.ac
  have hbad : (shadow d (lower F x G)).card ≤ (lower F x G).card :=
    (card_le_card (lower_shadow F G x d)).trans (by rw [hcard,h.tight.equal])
  have hne : (lower F x G).Nonempty := card_pos.mp
    (by rw [hcard];exact card_pos.mpr h.tight.nonempty)
  by_contra! hv
  obtain ⟨H,hH,hres⟩ := residual_below hd hne (hs.ac h.ac) hv (hs.large h.tight hd h.large)
    hbad (hs.no_layer h.tight hd h.ac h.large)
  have hle := h.minimal H hres (card_le_card ((support_sub hH).trans (lower_support F G x)))
  exact (hs.cheaper h.ac).not_ge (hle.trans (cost_mono hH))

theorem Least.test (h : Least d F) (hs : Selection F x G) :
    ∃ T : Finset α, x ∉ T ∧ T.card = d ∧
      (positive F x G).Shatters T ∧ (negative F x G).Shatters T :=
  (hs.rise_iff h.vc).mp (h.rise hs)

end VCShadow.Descent
#print axioms VCShadow.Descent.least_at_dimension
#print axioms VCShadow.Descent.Least.test
