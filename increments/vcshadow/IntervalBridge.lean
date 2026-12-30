import IntervalOverlap

/-!
# A projection criterion using only compatibility of lift sizes

For every minimal tight candidate it is necessary and sufficient to
find a member on which the pairs without conflicting intervals connect
the member. For two adjacent ranks this becomes an equal-union test.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {Q B : Finset α} {x y : α} {d k m : ℕ}

def Compatible (F : Finset (Finset α)) (x y : α) : Prop :=
  ∀ G ⊆ traces (restOf x y) F, ¬ Conflicts F (restOf x y) G

theorem compatible_good (h : Compatible F x y) (hv : F.vcDim ≤ d) (hl : Large d F) :
    GoodProjection d F x y := by
  unfold GoodProjection
  rw [cut_as_trace,cut_as_trace]
  exact interval_bound (traces_vc hv _) (fun A ha => Nat.le_of_succ_le (hl A ha)) Subset.rfl h

theorem uniform_compatible (hr : ∀ A ∈ F, A.card = m) (x y : α) : Compatible F x y := by
  intro G hg h
  obtain ⟨i,hi⟩ := h.1
  obtain ⟨X,hX,Y,hY,_,_,hbad⟩ := h.2 _ hi
  obtain ⟨A,ha,rfl⟩ := mem_image.mp (hg hX)
  obtain ⟨C,hc,he⟩ := mem_image.mp (hg hY)
  have hh := hbad C hc he
  exact hh.not_ge ((card_le_card inter_subset_right).trans ((hr A ha).trans (hr C hc).symm).le)

def IntervalConnectivity : Prop :=
  ∀ n d : ℕ, 3 ≤ d → ∀ F : Finset (Finset (Fin n)),
    IsAC F → F.vcDim ≤ d → Large d F → Tight d F →
    ∃ B ∈ F, ConnectedOn B (Compatible F)

theorem conjecture_iff_intervals : Conjecture ↔ IntervalConnectivity := by
  constructor
  · intro h n d hd F hac hv hl ht
    obtain ⟨s,Q,_,_,he⟩ := (h n d (by omega) F ht.nonempty hac hv hl).2.mp ht.equal
    have hr (A : Finset (Fin n)) (ha : A ∈ F) : A.card = s := by
      rw [he] at ha
      exact (mem_powersetCard.mp ha).2
    obtain ⟨B,hB⟩ := ht.nonempty
    refine ⟨B,hB,?_⟩
    intro C hc hne
    obtain ⟨x,hx⟩ := hne
    obtain ⟨y,hy⟩ := sdiff_nonempty.mpr hc.2
    exact ⟨x,hx,y,hy,uniform_compatible hr x y⟩
  intro h
  apply conjecture_iff_connected.mpr
  intro n d hd F hac hv hl ht
  obtain ⟨D,hD,hh⟩ := h n d hd F hac hv hl ht
  refine ⟨D,hD,?_⟩
  intro C hc hne
  obtain ⟨i,hi,j,hj,he⟩ := hh C hc hne
  exact ⟨i,hi,j,hj,compatible_good he hv hl⟩

theorem split_common (hk : 1 ≤ k) (hs : SolvesAt α k) (hm : k+1 < m)
    (hac : IsAC F) (hv : F.vcDim ≤ k+1)
    (hr : ∀ A ∈ F, A.card = m ∨ A.card = m+1)
    (hbad : (shadow (k+1) F).card ≤ F.card) (hn : ¬ Layer (k+1) F) (hb : B ∈ F) :
    ∃ C ⊂ B, C.Nonempty ∧ ∀ x ∈ C, ∀ y ∈ B \ C, ∃ R, CommonTraces m F (restOf x y) R := by
  have hl : Large (k+1) F := fun A ha => by have := hr A ha;omega
  obtain ⟨C,hc,hne,he⟩ := split_of_failure hk hs hac hv hl hbad hn hb
  refine ⟨C,hc,hne,?_⟩
  intro i hi j hj
  have hh := he i hi j hj
  rw [cut_as_trace,cut_as_trace] at hh
  exact common_traces_excess hm.le hv hr hh

theorem three_split_common (hm : 3 < m) (hac : IsAC F) (hv : F.vcDim ≤ 3)
    (hr : ∀ A ∈ F, A.card = m ∨ A.card = m+1)
    (hbad : (shadow 3 F).card ≤ F.card) (hn : ¬ Layer 3 F) (hb : B ∈ F) :
    ∃ C ⊂ B, C.Nonempty ∧ ∀ x ∈ C, ∀ y ∈ B \ C, ∃ R, CommonTraces m F (restOf x y) R :=
  split_common (by decide : 1 ≤ 2) (fun _ => dimension_two_shadow) hm hac hv hr hbad hn hb

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.conjecture_iff_intervals
#print axioms VCShadow.FieldProof.three_split_common
