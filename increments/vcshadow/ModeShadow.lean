import ModeLift

/-!
# Every nonlayer obstruction has a pattern avoiding each specified point

Both the remaining coordinates and all earlier double coordinates can
avoid the specified point. No assumption in lower dimensions is used.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {d k : ℕ} {x y : α} {B : Finset α}

def NoPattern (d : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ Q I : Finset α, ¬ Pattern d F Q I

def ModeEdge (d : ℕ) (F : Finset (Finset α)) (x y : α) : Prop :=
  ∀ Q I : Finset α, Pattern d F Q I → x ∈ Q ∪ I ∨ y ∈ Q

theorem ModeEdge.good (h : ModeEdge d F x y) (hv : F.vcDim ≤ d) (hl : Large d F) :
    GoodProjection d F x y := by
  unfold GoodProjection
  rw [cut_as_trace,cut_as_trace]
  by_contra! he
  obtain ⟨Q,I,hq,hi,hp⟩ := pattern_of_excess hv
    (fun A ha => Nat.le_of_succ_le (hl A ha)) he
  rcases h Q I hp with hh | hh
  · exact notMem_erase _ _ (mem_erase.mp (union_subset hq hi hh)).2
  exact notMem_erase _ _ (hq hh)

omit [Fintype α] in
theorem ModeEdge.lower (h : ModeEdge (k+1) F x y) (hac : IsAC F) :
    NoPattern k (twins x y F) := by
  intro Q I hp
  obtain ⟨hx,hy,he⟩ := hp.exchange hac
  exact (h _ _ he).elim hx hy

theorem NoPattern.classify (h : NoPattern d F) (hd : 1 ≤ d) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  induction d, hd using Nat.le_induction generalizing F with
  | base =>
    refine noGap_shadow (by decide) hne hac hv hl ?_
    intro S μ hgap
    have := card_pos.mpr hgap.1
    have := hgap.2.1
    omega
  | succ k hk ih =>
    by_cases hlt : F.card < (shadow (k+1) F).card
    · exact ⟨hlt.le,fun he => (hlt.ne he).elim,layer_eq_card⟩
    have hall : ExactAll k F := by
      intro x y hy
      have he : ModeEdge (k+1) F x y := fun Q I hp => (h Q I hp).elim
      exact exact_of_local hk hac hl (le_of_not_gt hlt) hy (he.good hv hl)
        (fun hh => ih (he.lower hac) hh (twins_ac hac x y)
          (double_vc (project_vc hv x) y) (twins_rank hac hl x y))
    have he := hall.layer hk hne hac hv hl
    exact ⟨(layer_eq_card he).le,fun _ => he,layer_eq_card⟩

theorem mode_split (hk : 1 ≤ k) (hac : IsAC F) (hv : F.vcDim ≤ k+1) (hl : Large (k+1) F)
    (hbad : (shadow (k+1) F).card ≤ F.card) (hn : ¬ Layer (k+1) F) (hb : B ∈ F) :
    ∃ C ⊂ B, C.Nonempty ∧ ∀ x ∈ C, ∀ y ∈ B \ C,
      ∃ Q I, Pattern (k+1) F Q I ∧ x ∉ Q ∪ I ∧ y ∉ Q := by
  by_contra! hh
  have hc : ConnectedOn B (ExactSwap k F) := by
    intro C hC hne
    obtain ⟨i,hi,j,hj,hij⟩ := hh C hC hne
    have he : ModeEdge (k+1) F i j :=
      fun Q I hP => or_iff_not_imp_left.mpr (fun hn' => hij Q I hP hn')
    have hj' : j ∈ nbr i F :=
      mem_nbr.mpr ⟨fun h => (mem_sdiff.mp hj).2 (h.symm ▸ hi),B,hb,hC.1 hi,(mem_sdiff.mp hj).1⟩
    exact ⟨i,hi,j,hj,exact_of_local hk hac hl hbad hj' (he.good hv hl)
      (fun hne' => (he.lower hac).classify hk hne' (twins_ac hac i j)
        (double_vc (project_vc hv i) j) (twins_rank hac hl i j))⟩
  have hf := connected_shadow hc hk hac hv hl hb
  exact hn (hf.2.mp (le_antisymm hf.1 hbad))

theorem failure_pattern (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F) (hbad : (shadow d F).card ≤ F.card)
    (hn : ¬ Layer d F) (x : α) :
    ∃ Q I, Pattern d F Q I ∧ x ∉ Q ∪ I := by
  by_contra! hh
  by_cases hx : x ∈ usedPoints F
  · cases d with
    | zero => omega
    | succ k =>
      by_cases h0 : k = 0
      · subst k
        have he := noGap_shadow hd hne hac hv hl (by
          intro S μ hgap
          have := card_pos.mpr hgap.1
          have := hgap.2.1
          omega)
        exact hn (he.2.mp (le_antisymm he.1 hbad))
      have hk : 1 ≤ k := by omega
      have hall : ExactAt k F x := by
        intro y hy
        have he : ModeEdge (k+1) F x y := fun Q I hp => Or.inl (hh Q I hp)
        exact exact_of_local hk hac hl hbad hy (he.good hv hl)
          (fun hne' => (he.lower hac).classify hk hne' (twins_ac hac x y)
            (double_vc (project_vc hv x) y) (twins_rank hac hl x y))
      exact hn (hall.layer hk hx hac hv hl)
  have hno : NoPattern d F := fun Q I hp => hx (hp.used (hh Q I hp))
  have he := hno.classify hd hne hac hv hl
  exact hn (he.2.mp (le_antisymm he.1 hbad))

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.mode_split
#print axioms VCShadow.FieldProof.failure_pattern
