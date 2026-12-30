import FieldDual

/-!
# A necessary obstruction to equality in positive characteristic

The degree of a face having a nonempty missing trace must vanish
in the coefficient field. The same trace imposes a normalization
on every facet that contains it.
-/
namespace VCShadow.FieldProof
open Finset
variable {K : Type*} [Field K] {α : Type*} [DecidableEq α]
    {d : ℕ} {F : Finset (Finset α)} {B S T E : Finset α}

def multiplicity (F : Finset (Finset α)) (S : Finset α) :=
  (univ.filter (fun A : F => S ⊆ A.val)).card

def Restricted (K : Type*) [Field K] (d : ℕ) (F : Finset (Finset α))
    (E B : Finset α) : Prop :=
  (multiplicity F E : K) = 0 ∧ B.card < d ∧
    ∀ T ⊆ E, T.card = d → B ⊆ T → ∀ w : α → K,
      Normalized F B w → ∑ i ∈ T \ B, w i = 1

variable [Fintype α]

theorem LinkSystem.inverse (hs : LinkSystem K d F) (ha : IsAC F)
    (hv : F.vcDim ≤ d) (he : F.card = (shadow d F).card) (ht : T ∈ shadow d F) :
    ∃ μ : F → K, Dual d F T μ := by
  have hsur : Function.Surjective (incidence K d F) := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := incidence K d F) ?_).mp (hs.independent ha hv)
    simpa only [Module.finrank_pi,Fintype.card_coe] using he
  exact of_incidence_surjective hsur ⟨T,ht⟩

theorem LinkSystem.restricts (hs : LinkSystem K d F) (ha : IsAC F) (hv : F.vcDim ≤ d)
    (he : F.card = (shadow d F).card) (hef : E ∈ shadow (d+1) F)
    (hm : Missing d F E B) (hne : B.Nonempty) : Restricted K d F E B := by
  obtain ⟨i,hi⟩ := hne
  obtain ⟨μ,hμ⟩ := hs.inverse ha hv he (subface hef (hm.sub hi))
  have hzero := hμ.missing_zero hs hm (fun h => notMem_erase i _ (h hi))
  have hne0 : moment μ ∅ ≠ 0 := by
    intro h
    have he1 := hμ.one
    rw [hμ.on_supersets hs ha hv Subset.rfl,h,mul_zero] at he1
    exact zero_ne_one he1
  rw [hμ.on_supersets hs ha hv (erase_subset i E)] at hzero
  have hdeg : (multiplicity F E : K) = 0 := (mul_eq_zero.mp hzero).resolve_right hne0
  obtain ⟨hc,A,hA,hEA⟩ := mem_shadow.mp hef
  have hlt : B.card < E.card := card_lt_card (show B ⊂ E from
    ⟨hm.sub,fun h => hm.absent A hA ((inter_eq_left.mpr hEA).trans (Subset.antisymm h hm.sub))⟩)
  have hh (U : Finset α) (hu : U ⊆ E) (huc : U.card = d) :
      ∃ ν : F → K, Dual d F U ν ∧ moment ν E = 0 := by
    have hmem := mem_shadow.mpr ⟨huc,A,hA,hu.trans hEA⟩
    obtain ⟨ν,hν⟩ := hs.inverse ha hv he hmem
    refine ⟨ν,hν,?_⟩
    rw [hν.on_supersets hs ha hv hu]
    change (multiplicity F E : K) * _ = _
    rw [hdeg,zero_mul]
  refine ⟨hdeg,?_,?_⟩
  · by_contra! hn
    have hbc : B.card = d := by omega
    obtain ⟨ν,hν,hz⟩ := hh B hm.sub hbc
    have hh := hν.missing_value hs hm Subset.rfl
    rw [sdiff_inter_self B E,hz,mul_zero] at hh
    have hB : moment ν B = 0 := by simpa [cell,moment] using hh
    exact zero_ne_one (hB.symm.trans hν.one)
  intro U hu huc hbu w hw
  obtain ⟨ν,hν,hz⟩ := hh U hu huc
  have hf := hν.local_value hs hm hbu hu hw
  rw [hz] at hf
  exact (sub_eq_zero.mp hf.symm).symm

theorem LinkSystem.classify (hs : LinkSystem K d F)
    (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F) (hv : F.vcDim ≤ d)
    (hl : Large d F)
    (hn : ∀ E ∈ shadow (d+1) F, ∀ B, Missing d F E B → B.Nonempty →
      ¬ Restricted K d F E B) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  refine ⟨hs.bound hac hv,?_,layer_eq_card⟩
  intro he
  refine (difference_shadow hd hne hac hv hl ?_).2.mp he
  intro A ha C hc
  by_contra! hlarge
  obtain ⟨E,hE,hec⟩ := exists_subset_card_eq (show d+1 ≤ (C \ A).card from hlarge)
  have hef := mem_shadow.mpr ⟨hec,C,hc,hE.trans sdiff_subset⟩
  obtain ⟨B,hB⟩ := exists_missing hv hec
  have hneB : B.Nonempty := by
    by_contra! h
    exact hB.absent A ha ((disjoint_iff_inter_eq_empty.mp (subset_sdiff.mp hE).2).trans h.symm)
  exact hn E hef B hB hneB (hs.restricts hac hv he hef hB hneB)

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.LinkSystem.restricts
#print axioms VCShadow.FieldProof.LinkSystem.classify
