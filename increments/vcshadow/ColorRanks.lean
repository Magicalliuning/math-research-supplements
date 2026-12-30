import ColorTransfer

/-!
# Ordinary inclusion rows when each exterior point determines the rank

The members wholly inside Q have one common size. On Q itself rows of
different sizes may overlap in any way.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {d k : ℕ} {Q : Finset α} {x y : α}

def RankCut (F : Finset (Finset α)) (Q : Finset α) : Prop :=
  Coloring F Q (fun A => A.val.card)

theorem RankCut.transfer (h : RankCut F Q) (hl : ∀ A ∈ F, d ≤ A.card) :
    ColorTransfer d F (shadow d F) Q (fun A => A.val.card) (rankCoeff d)
      (fun A => row d F A.val) := by
  refine ⟨h,?_,?_⟩
  · intro A S hs
    have := hl A.val A.property
    exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  intro A S hs
  have hh (U : shadow d F) :
      (if S ⊆ U.val then row d F A.val U else 0) =
      (if S ⊆ U.val ∧ U.val ⊆ A.val then (1:ℚ) else 0) := by
    by_cases ht : S ⊆ U.val <;> simp [ht,row]
  unfold moment
  simp_rw [hh]
  by_cases hsa : S ⊆ A.val
  · have hhA : InHull F A.val := ⟨_,A.property,Subset.rfl⟩
    rw [if_pos hsa,← sum_filter,sum_const,nsmul_eq_mul,mul_one,fibre_card hhA hsa d hs]
    rfl
  rw [if_neg hsa]
  exact sum_eq_zero fun _ _ => if_neg fun hh' => hsa (hh'.1.trans hh'.2)

theorem RankCut.lower (h : RankCut F Q) (hac : IsAC F) (hx : x ∈ Q) (y : α) :
    RankCut (twins x y F) Q := by
  let f (A : twins x y F) : F := ⟨_,(twins_lift hac A.property).2.2.1⟩
  have hf (A : twins x y F) : (f A).val.card = A.val.card+1 :=
    card_insert_of_notMem (twins_lift hac A.property).1
  constructor
  · intro A B ha hb
    have he := h.inside (f A) (f B) (insert_subset_iff.mpr ⟨hx,ha⟩)
      (insert_subset_iff.mpr ⟨hx,hb⟩)
    change (f A).val.card = (f B).val.card at he
    rw [hf,hf] at he
    exact Nat.succ.inj he
  intro i hi A B ha hb
  have he := h.outside i hi (f A) (f B) (mem_insert_of_mem ha) (mem_insert_of_mem hb)
  change (f A).val.card = (f B).val.card at he
  rw [hf,hf] at he
  exact Nat.succ.inj he

theorem RankCut.expand (h : RankCut F Q) (hf : ¬ ∃ A ∈ F, A ⊆ Q)
    (B : F) : RankCut F (Q ∪ B.val) := by
  have hr (A : F) (ha : A.val ⊆ Q ∪ B.val) : A.val.card = B.val.card := by
    obtain ⟨i,hi⟩ := sdiff_nonempty.mpr (show ¬ A.val ⊆ Q from
      fun hh => hf ⟨_,A.property,hh⟩)
    obtain ⟨hia,hiq⟩ := mem_sdiff.mp hi
    exact h.outside i hiq A B hia ((mem_union.mp (ha hia)).resolve_left hiq)
  exact ⟨fun A D ha hd => (hr A ha).trans (hr D hd).symm,
    fun i hi => h.outside i (fun hh => hi (mem_union_left _ hh))⟩

variable [Fintype α]

theorem RankCut.independent (h : RankCut F Q) (hv : F.vcDim ≤ d)
    (hl : ∀ A ∈ F, d ≤ A.card) : Function.Injective (VCShadow.incidence d F) := by
  intro μ ν he
  have hz : VCShadow.incidence d F (μ-ν) = 0 := by rw [map_sub,he,sub_self]
  have hs := (incidence_as_sum d (μ-ν)).symm.trans hz
  have hi := (h.transfer hl).independent hv
  exact sub_eq_zero.mp (funext (Fintype.linearIndependent_iff.mp hi (μ-ν) hs))

theorem RankCut.good (h : RankCut F Q) (hv : F.vcDim ≤ d)
    (hl : Large d F) (hx : x ∈ Q) (hy : y ∈ Q) : GoodProjection d F x y := by
  unfold GoodProjection
  rw [cut_as_trace,cut_as_trace]
  exact (h.transfer (d := d) (fun A ha => Nat.le_of_succ_le (hl A ha))).traces_le hv
    (fun _ hn => mem_erase.mpr ⟨fun he => hn (he.symm ▸ hy),
      mem_erase.mpr ⟨fun he => hn (he.symm ▸ hx),mem_univ _⟩⟩)

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.RankCut.independent
#print axioms VCShadow.FieldProof.RankCut.good
