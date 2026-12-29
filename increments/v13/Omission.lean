import Moments

open Set MeasureTheory
noncomputable section
namespace V13.Partition

variable {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → E}

/-- Volume fraction of cells that miss label i in the fan with apex r. -/
def omitWeight (v : ι → E) (r i : ι) :=
  ∑' s : Cells v r, if i ∈ s.val then (0:ℝ) else fraction v s.val

theorem omitSelf (v : ι → E) (r : ι) : omitWeight v r r = 0 := by
  have eq (s : Cells v r) : (if r ∈ s.val then (0:ℝ) else fraction v s.val) = 0 := if_pos s.property.1
  simp only [omitWeight,eq,tsum_zero]

theorem nonneg (h : Body (hull v)) (r i : ι) : 0 ≤ omitWeight v r i := by
  unfold omitWeight; apply tsum_nonneg
  intro s
  split
  · exact le_rfl
  exact div_nonneg (cellBody s).pos.le h.pos.le

theorem missingMean (h : Body (hull v)) (r : ι) (b : ℝ) (u : E) :
    (∑ i, omitWeight v r i * aff b u (v i)) =
      (∑ i, aff b u (v i)) - 4*aff b u (centroid (hull v)) := by
  classical
  let : Fintype (Cells v r) := Fintype.ofFinite _
  have total := fractionSum h r
  have moment := firstMoment h r b u
  rw [tsum_fintype] at total moment
  simp only [omitWeight,tsum_fintype,Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ s : Cells v r, fraction v s.val *
      ((∑ i, aff b u (v i)) - trace1 v s.val (aff b u)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        have t := Finset.sum_add_sum_compl s.val (fun i => aff b u (v i))
        have d : (∑ i, aff b u (v i)) - trace1 v s.val (aff b u) =
            ∑ i ∈ s.valᶜ, aff b u (v i) := by unfold trace1; rw [← t,add_sub_cancel_left]
        rw [d,Finset.mul_sum]
        rw [← Finset.sum_indicator_subset (fun i => fraction v s.val * aff b u (v i))
          (Finset.subset_univ s.valᶜ)]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ s.val <;> simp [hi,indicator]
    _ = _ := by
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,total,one_mul,moment]

theorem sumFive (h : Body (hull v)) (n : Fintype.card ι = 5) (r : ι) :
    ∑ i, omitWeight v r i = 1 := by
  have eq := missingMean h r 1 0
  simp [aff,n] at eq
  linarith

theorem samePoint (h : Body (hull v)) (r p : ι) :
    point v (omitWeight v r) = point v (omitWeight v p) := by
  apply ext_inner_left ℝ
  intro u
  have eq := (missingMean h r 0 u).trans (missingMean h p 0 u).symm
  simpa only [point,inner_sum,real_inner_smul_right,aff,zero_add] using eq

def rest (i : ι) := Finset.univ.erase i

@[simp] theorem inRest (i j : ι) : j ∈ rest i ↔ j ≠ i := by simp [rest]

theorem oneCell (n : Fintype.card ι = 5) (p q : ι) (s : Cells v p)
    (miss : q ∉ s.val) : s.val = rest q := by
  have le : s.val ⊆ rest q := fun i hi => (inRest _ _).mpr (fun e => miss (e ▸ hi))
  apply Finset.eq_of_subset_of_card_le le
  rw [s.property.2.2,rest,Finset.card_erase_of_mem (Finset.mem_univ q),Finset.card_univ,n]

theorem omitEq (n : Fintype.card ι = 5) (p q : ι) (nz : omitWeight v p q ≠ 0) :
    omitWeight v p q = fraction v (rest q) := by
  classical
  let : Fintype (Cells v p) := Fintype.ofFinite _
  unfold omitWeight at *
  rw [tsum_fintype] at nz ⊢
  have existsCell : ∃ s : Cells v p, q ∉ s.val := by
    by_contra! all
    exact nz (Finset.sum_eq_zero (fun s _ => if_pos (all s)))
  obtain ⟨s,ns⟩ := existsCell
  rw [Finset.sum_eq_single s,if_neg ns,oneCell n p q s ns]
  · intro t _ ne
    apply if_pos
    by_contra nt
    exact ne (Subtype.ext ((oneCell n p q t nt).trans (oneCell n p q s ns).symm))
  · exact fun no => (no (Finset.mem_univ s)).elim

theorem realizes (h : Body (hull v)) (n : Fintype.card ι = 5) (q : ι)
    (ai : AffineIndependent ℝ (fun i : rest q => v i.val)) :
    ∃ p, omitWeight v p q = fraction v (rest q) := by
  by_cases nz : ∃ p, omitWeight v p q ≠ 0
  · obtain ⟨p,hp⟩ := nz; exact ⟨p,omitEq n p q hp⟩
  push Not at nz
  have agree (p : ι) : omitWeight v q p = 0 := by
    by_cases eq : p = q
    · subst p; exact omitSelf v q
    let w := omitWeight v q - omitWeight v p
    have sum : ∑ i, w i = 0 := by simp [w,Finset.sum_sub_distrib,sumFive h n]
    have vec : ∑ i, w i • v i = 0 := by
      simp only [w,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (samePoint h q p)
    have wq : w q = 0 := by simp [w,nz]
    have se : ∑ i ∈ rest q, w i = 0 := by
      have e := Finset.sum_erase_add Finset.univ w (Finset.mem_univ q)
      rw [wq,add_zero,sum] at e; exact e
    have ve : ∑ i ∈ rest q, w i • v i = 0 := by
      have e := Finset.sum_erase_add Finset.univ (fun i => w i • v i) (Finset.mem_univ q)
      rw [wq,zero_smul,add_zero,vec] at e;exact e
    rw [← Finset.sum_finset_coe] at se ve
    have z := affineIndependent_iff.mp ai Finset.univ (fun i => w i.val) se ve
      ⟨p,(inRest _ _).mpr eq⟩ (Finset.mem_univ _)
    simpa [w,omitSelf] using z
  have e := sumFive h n q
  simp [agree] at e

end V13.Partition
