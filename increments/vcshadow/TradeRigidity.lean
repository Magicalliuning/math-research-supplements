import TraceMovement
import TradeLift

/-!
# Excluding every nonempty missing trace below the top residue

At equality the signed facet vector gives a zero cell. The weights
forced by that cell contradict the difference between the two orders
r and d in the field.
-/
namespace VCShadow.FieldProof
open Finset
variable {K : Type*} [Field K] {α : Type*} [DecidableEq α] [Fintype α]
    {F : Finset (Finset α)} {r d : ℕ} {B T E : Finset α}

theorem Level.no_nonempty (h : Level K r F) (hsc : GoodScalars K d) (hr : r < d)
    (hl : ∀ A ∈ F, d + r + 1 ≤ A.card) (hac : IsAC F) (hv : F.vcDim ≤ d)
    (he : F.card = (shadow d F).card) (hef : E ∈ shadow (d+1) F)
    (hm : Missing d F E B) (hne : B.Nonempty) : False := by
  obtain ⟨_,A,ha,hea⟩ := mem_shadow.mp hef
  obtain ⟨j,hj⟩ := sdiff_nonempty.mpr (show ¬ E ⊆ B from fun hh =>
    hm.absent A ha ((inter_eq_left.mpr hea).trans (Subset.antisymm hh hm.sub)))
  obtain ⟨hje,hjb⟩ := mem_sdiff.mp hj
  let U := E.erase j
  have hju : j ∉ U := notMem_erase _ _
  have hU : insert j U = E := insert_erase hje
  have huc : U.card = d := (mem_shadow.mp (subface hef hje)).1
  have hbu : B ⊆ U := subset_erase.mpr ⟨hm.sub,hjb⟩
  obtain ⟨P,hbp,hpu,hpc,μ,h1,h0,hi,ho⟩ :=
    h.facet hsc hr hl hac hv he (show insert j U ∈ shadow (d+1) F by rwa [hU]) hju hbu hne
  have hcell : cell μ B (insert j U \ B) = 0 := by rw [hU];exact missing_cell_zero hm μ
  have hcp := move_zero_cell hbp (hpu.trans (subset_insert _ _)) hcell hi
  have hct := zero_at_facet huc hju hpu hcp h0 ho
  let w : α → K := fun _ => 1
  have hgap : (∑ i ∈ P, w i) ≠ (r : K) := by
    simp only [w,sum_const,nsmul_eq_mul,mul_one]
    exact (hsc r _ hpc ((card_le_card hpu).trans huc.le)).symm
  have hw : Normalized F P (normalizedWeight w r P) := by
    intro X hx hpx
    apply (normalized_sum hgap hpx).mpr
    simp only [w,sum_const,nsmul_eq_mul,mul_one]
    exact h X hx
  have heq := (normalized_sum hgap hpu).mp (zero_cell_normalizes huc hpu h1 hct ho hw)
  simp only [w,sum_const,nsmul_eq_mul,mul_one,huc] at heq
  exact (hsc r d hr le_rfl) heq.symm

theorem Level.classify (h : Level K r F) (hsc : GoodScalars K d) (hr : r < d)
    (hl : ∀ A ∈ F, d + r + 1 ≤ A.card) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ d) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  have hd : 1 ≤ d := by omega
  have hlarge : Large d F := fun A ha => by have := hl A ha; omega
  refine ⟨h.bound hsc hr (fun A ha => Nat.le_of_succ_le (hl A ha)) hac hv,?_,layer_eq_card⟩
  intro he
  refine (difference_shadow hd hne hac hv hlarge ?_).2.mp he
  intro A ha C hc
  by_contra! hlarge'
  obtain ⟨E,hE,hec⟩ := exists_subset_card_eq (show d+1 ≤ (C \ A).card from hlarge')
  have hef := mem_shadow.mpr ⟨hec,C,hc,hE.trans sdiff_subset⟩
  obtain ⟨B,hB⟩ := exists_missing hv hec
  have hneB : B.Nonempty := by
    by_contra! heq
    exact hB.absent A ha ((disjoint_iff_inter_eq_empty.mp (subset_sdiff.mp hE).2).trans heq.symm)
  exact h.no_nonempty hsc hr hl hac hv he hef hB hneB

theorem congruent_shadow {p : ℕ} (hp : p.Prime) (hd : 1 ≤ d) (hdp : d < p)
    (hne : F.Nonempty) (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F)
    (hm : ∀ A ∈ F, A.card % p = r) (hr : r ≠ d) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  obtain ⟨A,ha⟩ := hne
  have hrp : r < p := (hm A ha) ▸ Nat.mod_lt _ hp.pos
  rcases hr.lt_or_gt with hlt | hgt
  · let _ : Fact p.Prime := ⟨hp⟩
    exact ((level_iff hrp).mpr hm).classify (prime_scalars hdp) hlt
      (low_residue_size hdp hl hlt.le hm) ⟨A,ha⟩ hac hv
  exact zero_or_high_shadow hp hd hdp ⟨A,ha⟩ hac hv hl hrp (Or.inr hgt) hm

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.Level.no_nonempty
#print axioms VCShadow.FieldProof.Level.classify
#print axioms VCShadow.FieldProof.congruent_shadow
