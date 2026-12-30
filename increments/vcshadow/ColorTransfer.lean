import ColorMoments

/-!
# Transferring the low tests with separate multipliers on many groups

Taking traces while retaining all exterior points keeps the same
color restrictions. The source may be a general family.
-/
namespace VCShadow.FieldProof
open Finset
variable {α γ K : Type*} [DecidableEq α] [Field K]
    {F G : Finset (Finset α)} {d : ℕ} {Q R : Finset α}
    {r : F → γ} {v : F → G → K} {c : γ → Finset α → K}

structure ColorTransfer (d : ℕ) (F G : Finset (Finset α)) (Q : Finset α)
    (r : F → γ) (c : γ → Finset α → K) (v : F → G → K) : Prop where
  groups : Coloring F Q r
  nz : ∀ A : F, ∀ S : Finset α, S.card ≤ d → c (r A) S ≠ 0
  rows : ∀ A : F, ∀ S : Finset α, S.card ≤ d →
      moment (v A) S = if S ⊆ A.val then c (r A) S else 0

theorem ColorTransfer.restrict (h : ColorTransfer d F G Q r c v)
    (hr : ∀ i : α, i ∉ Q → i ∈ R) :
    ∃ (r' : traces R F → γ) (v' : traces R F → traces R G → K),
      ColorTransfer d (traces R F) (traces R G) Q r' c v' := by
  have hrep (X : traces R F) : ∃ A : F, R ∩ A.val = X.val := by
    obtain ⟨A,ha,he⟩ := mem_image.mp X.property
    exact ⟨⟨A,ha⟩,he⟩
  choose f hf using hrep
  have hsub (X : traces R F) (hx : X.val ⊆ Q) : (f X).val ⊆ Q := by
    intro i hi
    by_contra hn
    exact hn (hx ((hf X).subset (mem_inter.mpr ⟨hr i hn,hi⟩)))
  have hmem (X : traces R F) (i : α) (hi : i ∈ X.val) : i ∈ (f X).val :=
    (mem_inter.mp ((hf X).symm.subset hi)).2
  refine ⟨fun X => r (f X),fun X => pushTrace R (v (f X)),⟨⟨?_,?_⟩,?_,?_⟩⟩
  · exact fun A B ha hb => h.groups.inside _ _ (hsub A ha) (hsub B hb)
  · exact fun i hi A B ha hb => h.groups.outside i hi _ _ (hmem A i ha) (hmem B i hb)
  · exact fun X => h.nz (f X)
  intro X S hs
  rw [pushTrace_moment,h.rows _ _ hs,← hf X]
  by_cases hsr : S ⊆ R <;> simp [hsr,subset_inter_iff]

variable [Fintype α]

theorem ColorTransfer.independent (h : ColorTransfer d F G Q r c v)
    (hv : F.vcDim ≤ d) : LinearIndependent K v := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro μ he
  have hz : μ = 0 := by
    apply color_injective h.groups hv h.nz
    intro S hs
    have heval := congrArg (evalMoment K G S) he
    rw [map_sum,map_zero] at heval
    refine Eq.trans ?_ heval
    unfold moment reweight
    refine sum_congr rfl ?_
    intro A _
    rw [map_smul,smul_eq_mul]
    change _ = μ A * moment (v A) S
    rw [h.rows A S hs]
    by_cases hsa : S ⊆ A.val <;> simp [hsa]
  exact fun A => congrFun hz A

theorem ColorTransfer.bound (h : ColorTransfer d F G Q r c v) (hv : F.vcDim ≤ d) :
    F.card ≤ G.card := by
  have hc := (h.independent hv).fintype_card_le_finrank
  simpa only [Module.finrank_pi,Fintype.card_coe] using hc

theorem ColorTransfer.traces_le (h : ColorTransfer d F G Q r c v) (hv : F.vcDim ≤ d)
    (hr : ∀ i : α, i ∉ Q → i ∈ R) :
    (traces R F).card ≤ (traces R G).card := by
  obtain ⟨_,_,hh⟩ := h.restrict hr
  exact hh.bound (traces_vc hv R)

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.ColorTransfer.independent
#print axioms VCShadow.FieldProof.ColorTransfer.traces_le
