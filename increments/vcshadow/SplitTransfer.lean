import CutMoments
import FaceTransfer

/-!
# Two diagonal systems sharing a target

An arbitrary choice of coefficients is allowed on either side of a
support cut. The two sides are transferred to the same target even
when their coefficient systems disagree.
-/
namespace VCShadow.FieldProof
open Finset
variable {K : Type*} [Field K] {α : Type*} [DecidableEq α]
    {F G : Finset (Finset α)} {Q R : Finset α} {d : ℕ}
    {a b : Finset α → K} {v : F → G → K}

structure CutTransfer (d : ℕ) (F G : Finset (Finset α)) (Q : Finset α)
    (a b : Finset α → K) : Prop where
  left : ∀ S : Finset α, S.card ≤ d → a S ≠ 0
  right : ∀ S : Finset α, S.card ≤ d → b S ≠ 0
  rows : ∀ A ∈ F, ∃ v : G → K, ∀ S : Finset α, S.card ≤ d →
    moment v S = if S ⊆ A then (if A ⊆ Q then b S else a S) else 0

theorem CutTransfer.restrict (h : CutTransfer d F G Q a b)
    (hr : ∀ i : α, i ∉ Q → i ∈ R) :
    CutTransfer d (traces R F) (traces R G) Q a b := by
  refine ⟨h.left,h.right,?_⟩
  intro X hx
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨w,hw⟩ := h.rows A ha
  refine ⟨pushTrace R w,?_⟩
  intro S hs
  have he : R ∩ A ⊆ Q ↔ A ⊆ Q := by
    refine ⟨?_,fun hh => inter_subset_right.trans hh⟩
    intro hh i hi
    by_contra hn
    exact hn (hh (mem_inter.mpr ⟨hr i hn,hi⟩))
  rw [pushTrace_moment,hw S hs]
  by_cases hsr : S ⊆ R <;> simp [he,hsr,subset_inter_iff]

variable [Fintype α]

theorem cut_independent (hv : F.vcDim ≤ d)
    (ha : ∀ S : Finset α, S.card ≤ d → a S ≠ 0)
    (hb : ∀ S : Finset α, S.card ≤ d → b S ≠ 0)
    (hh : ∀ A : F, ∀ S : Finset α, S.card ≤ d →
      moment (v A) S = if S ⊆ A.val then (if A.val ⊆ Q then b S else a S) else 0) :
    LinearIndependent K v := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro μ he
  have hz : μ = 0 := by
    apply cut_injective (Q := Q) hv ha hb
    intro S hs
    have heval := congrArg (evalMoment K G S) he
    rw [map_sum,map_zero] at heval
    refine Eq.trans ?_ heval
    unfold moment splitWeight
    refine sum_congr rfl ?_
    intro A _
    rw [map_smul,smul_eq_mul]
    change _ = μ A * moment (v A) S
    rw [hh A S hs]
    by_cases hsa : S ⊆ A.val <;> simp [hsa]
  exact fun A => congrFun hz A

theorem CutTransfer.bound (h : CutTransfer d F G Q a b) (hv : F.vcDim ≤ d) :
    F.card ≤ G.card := by
  have hh (A : F) := h.rows A.val A.property
  choose f hf using hh
  have hi := cut_independent (v := f) hv h.left h.right hf
  have hc := hi.fintype_card_le_finrank
  simpa only [Module.finrank_pi,Fintype.card_coe] using hc

theorem CutTransfer.traces_le (h : CutTransfer d F G Q a b) (hv : F.vcDim ≤ d)
    (hr : ∀ i : α, i ∉ Q → i ∈ R) :
    (traces R F).card ≤ (traces R G).card :=
  (h.restrict hr).bound (traces_vc hv R)

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.cut_independent
#print axioms VCShadow.FieldProof.CutTransfer.traces_le
