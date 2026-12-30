import FieldMoments

/-!
# Diagonal transfer of low moments

The source need only have bounded VC dimension. A transfer reproduces
its inclusion moments through order d on a second family, up to a
common nonzero multiplier for each test. This survives taking traces
on every coordinate set, with duplicate traces discarded.
-/
namespace VCShadow.FieldProof
open Finset
variable {K : Type*} [Field K] {α : Type*} [DecidableEq α]
    {d : ℕ} {F G : Finset (Finset α)} {c : Finset α → K}

structure Transfer (d : ℕ) (F G : Finset (Finset α)) (c : Finset α → K) : Prop where
  nz : ∀ S : Finset α, S.card ≤ d → c S ≠ 0
  rows : ∀ A ∈ F, ∃ v : G → K, ∀ S : Finset α, S.card ≤ d →
    moment v S = if S ⊆ A then c S else 0

def traces (Q : Finset α) (F : Finset (Finset α)) := F.image fun A => Q ∩ A

theorem traces_vc (hv : F.vcDim ≤ d) (Q : Finset α) : (traces Q F).vcDim ≤ d := by
  apply vc_iff.mpr
  intro S h
  obtain ⟨U,hU,hSU⟩ := h.exists_superset
  obtain ⟨A,_,rfl⟩ := mem_image.mp hU
  have hSQ := hSU.trans inter_subset_left
  apply vc_iff.mp hv
  intro R hr
  obtain ⟨V,hV,he⟩ := h hr
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hV
  rw [← inter_assoc,inter_eq_left.mpr hSQ] at he
  exact ⟨B,hB,he⟩

def pushTrace (Q : Finset α) (v : G → K) (U : traces Q G) : K :=
  ∑ T : G, if Q ∩ T.val = U.val then v T else 0

theorem pushTrace_moment (Q : Finset α) (v : G → K) (S : Finset α) :
    moment (pushTrace Q v) S = if S ⊆ Q then moment v S else 0 := by
  by_cases hs : S ⊆ Q
  · rw [if_pos hs]
    unfold moment pushTrace
    have hsum (U : traces Q G) :
        (if S ⊆ U.val then ∑ T : G, if Q ∩ T.val = U.val then v T else 0 else 0) =
        ∑ T : G, if Q ∩ T.val = U.val then (if S ⊆ U.val then v T else 0) else 0 := by
      by_cases h : S ⊆ U.val <;> simp [h]
    simp_rw [hsum]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro T _
    let U : traces Q G := ⟨Q ∩ T.val,mem_image_of_mem (fun X => Q ∩ X) T.property⟩
    rw [sum_eq_single U]
    · simp [U,subset_inter_iff,hs]
    · intro V _ hn
      exact if_neg fun he => hn (Subtype.ext he.symm)
    intro h
    exact (h (mem_univ _)).elim
  rw [if_neg hs]
  refine sum_eq_zero ?_
  intro U _
  have hu : U.val ⊆ Q := by
    obtain ⟨T,_,he⟩ := mem_image.mp U.property
    rw [← he]
    exact inter_subset_left
  exact if_neg (fun hh => hs (hh.trans hu))

theorem Transfer.restrict (h : Transfer d F G c) (Q : Finset α) :
    Transfer d (traces Q F) (traces Q G) c := by
  refine ⟨h.nz,?_⟩
  intro U hu
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hu
  obtain ⟨v,hv⟩ := h.rows A ha
  refine ⟨pushTrace Q v,?_⟩
  intro S hs
  rw [pushTrace_moment,hv S hs]
  by_cases hq : S ⊆ Q <;> simp [subset_inter_iff,hq]

def evalMoment (K : Type*) [Field K] (G : Finset (Finset α)) (S : Finset α) :
    (G → K) →ₗ[K] K where
  toFun v := moment v S
  map_add' u v := by
    simp only [moment,Pi.add_apply,← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by split <;> simp)
  map_smul' a v := by
    simp only [moment,RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl (fun _ _ => by split <;> simp)

variable [Fintype α]

theorem low_zero_any (hv : F.vcDim ≤ d) {μ : F → K}
    (hz : ∀ S : Finset α, S.card ≤ d → moment μ S = 0) : μ = 0 := by
  have he := moments_vanish hv hz
  funext A
  have hc : cell μ A.val (univ \ A.val) = 0 := by
    rw [cell_formula μ _ _ disjoint_sdiff (fun U _ _ => he U),he,mul_zero]
  unfold cell at hc
  rw [sum_eq_single A] at hc
  · have hd : Disjoint (univ \ A.val) A.val := disjoint_sdiff.symm
    simpa [hd] using hc
  · intro B _ hn
    apply if_neg
    rintro ⟨hab,hd⟩
    apply hn
    apply Subtype.ext
    refine Subset.antisymm ?_ hab
    intro i hi
    by_contra hnot
    exact disjoint_left.mp hd (mem_sdiff.mpr ⟨mem_univ _,hnot⟩) hi
  intro h
  exact (h (mem_univ _)).elim

theorem Transfer.bound (h : Transfer d F G c) (hv : F.vcDim ≤ d) : F.card ≤ G.card := by
  have hh (A : F) := h.rows A.val A.property
  choose v hv' using hh
  have hlin : LinearIndependent K v := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro μ he
    have hz : μ = 0 := by
      apply low_zero_any hv
      intro S hs
      have heval := congrArg (evalMoment K G S) he
      rw [map_sum,map_zero] at heval
      have heq : moment μ S * c S = 0 := by
        rw [← heval]
        unfold moment
        rw [sum_mul]
        refine sum_congr rfl ?_
        intro A _
        rw [map_smul,smul_eq_mul]
        change _ = μ A * moment (v A) S
        rw [hv' A S hs]
        split <;> simp
      exact (mul_eq_zero.mp heq).resolve_right (h.nz S hs)
    exact fun A => congrFun hz A
  have hc := hlin.fintype_card_le_finrank
  simpa only [Module.finrank_pi,Fintype.card_coe] using hc

theorem Transfer.traces_le (h : Transfer d F G c) (hv : F.vcDim ≤ d) (Q : Finset α) :
    (traces Q F).card ≤ (traces Q G).card :=
  (h.restrict Q).bound (traces_vc hv Q)

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.Transfer.bound
#print axioms VCShadow.FieldProof.Transfer.traces_le
