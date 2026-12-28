import ShadowOutsideEquality

/-!
# Extending a measure from the residual part of the middle shadow

When the shadow inequality is tight, any measure supported on the
r-subsets of larger members that sums to zero in every such member
extends to a measure on the full r-shadow with all low moments zero.
-/

namespace VCShadow

open Finset

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {d r : ℕ}
variable {ν : shadow r F → ℚ} {Q E P : Finset α}

def KillsLarger (F : Finset (Finset α)) (r : ℕ) (ν : shadow r F → ℚ) : Prop :=
  ∀ B ∈ F, r < B.card → sumInside F r B ν = 0

theorem KillsLarger.dot (h : KillsLarger F r ν) (hac : IsAC F) (d : ℕ) (μ : F → ℚ) :
    ∑ R ∈ residual F r, ν R * lowerFamily d r μ R = 0 := by
  unfold lowerFamily
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero ?_
  intro B _
  rcases le_or_gt B.val.card r with hl | hl
  · exact residual_dot_small ν (μ B) B.property hl
  · exact residual_dot_zero ν (μ B) (row_no_original hac B.property hl Subset.rfl)
      (h B.val B.property hl)

theorem moment_off_shadow (ν : shadow r F → ℚ) (T : Finset α)
    (ht : T.card = d) (hn : T ∉ shadow d F) : moment ν T = 0 := by
  refine sum_eq_zero ?_
  intro R _
  apply if_neg
  intro htr
  obtain ⟨_, A, ha, hra⟩ := mem_shadow.mp R.property
  exact hn (mem_shadow.mpr ⟨ht,A,ha,htr.trans hra⟩)

structure Middle (d r : ℕ) (F : Finset (Finset α)) (Q : Finset α) : Prop where
  ac : IsAC F
  vc : F.vcDim ≤ d
  large : d < r
  lower : ∀ A ∈ F, r ≤ A.card
  supp : ∀ A ∈ F, A ⊆ Q
  upper : ∀ A ∈ F, r < A.card → (Q \ A).card ≤ d
  tight : F.card = (shadow d F).card

theorem Middle.out (h : Middle d r F Q) :
    ∀ B ∈ F, r < B.card → OutsideVC d r F B :=
  fun B hb hl => outside_of_few h.supp (h.upper B hb hl)

variable [Fintype α]

theorem Middle.surj (h : Middle d r F Q) : Function.Surjective (incidence d F) := by
  have ht : EitherTest d F := fun A ha =>
    Or.inr fun B hb hl => outside_of_few h.supp (h.upper _ hb ((h.lower A ha).trans_lt hl))
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := incidence d F) ?_).mp (ht.injective h.ac
      (fun A ha => h.large.trans_le (h.lower A ha)) h.vc)
  simpa only [Module.finrank_pi, Fintype.card_coe] using h.tight

theorem Middle.extend (h : Middle d r F Q) (hkill : KillsLarger F r ν) :
    ∃ τ : shadow r F → ℚ, (∀ T : Finset α, T.card ≤ d → moment τ T = 0) ∧
      ∀ R : shadow r F, R.val ∉ F → τ R = ν R := by
  obtain ⟨μ, hμ⟩ := h.surj (fun T : shadow d F => moment ν T.val)
  let g := lowerFamily d r μ
  have hz (T : Finset α) (ht : T.card = d) : moment (ν - g) T = 0 := by
    rw [moment_sub, show moment g T = moment μ T from lowerFamily_moment h.large.le
      (fun A hlt => ((h.lower _ A.property).not_gt hlt).elim) ht]
    by_cases hf : T ∈ shadow d F
    · exact sub_eq_zero.mpr (congrFun hμ ⟨T,hf⟩).symm
    · rw [moment_off_shadow ν T ht hf]
      exact sub_eq_zero.mpr (sum_eq_zero (s := univ) (f := fun A : F =>
        if T ⊆ A.val then μ A else 0)
        (fun A _ => if_neg fun hta => hf (mem_shadow.mpr ⟨ht,A.val,A.property,hta⟩))).symm
  have h1 : ∑ R ∈ residual F r, (ν R - g R) * g R = 0 :=
    residual_dot_family h.ac h.large.le h.out μ (ν - g) hz
  have h2 : ∑ R ∈ residual F r, ν R * g R = 0 := hkill.dot h.ac d μ
  simp_rw [sub_mul, sum_sub_distrib, h2, zero_sub, neg_eq_zero] at h1
  refine ⟨ν - g, uniform_moments h.large.le hz, ?_⟩
  intro R hr
  rw [Pi.sub_apply, residual_vanish h1 R hr, sub_zero]

theorem Middle.missing_equation {ν : shadow (d+1) F → ℚ} (h : Middle d (d+1) F Q)
    (hkill : KillsLarger F (d+1) ν) (he : E ∈ shadow (d+1) F) (hne : E ∉ F)
    (hm : Missing d F E P) :
    cell ν P (E \ P) = (-1 : ℚ) ^ (E \ P).card * ν ⟨E,he⟩ := by
  obtain ⟨τ, hz, heq⟩ := h.extend hkill
  have hcell : cell ν P (E \ P) = cell τ P (E \ P) := by
    refine sum_congr rfl ?_
    intro R _
    by_cases hcond : P ⊆ R.val ∧ Disjoint (E \ P) R.val
    · have hnp : R.val ∉ F := by
        intro hr
        apply hm.absent _ hr
        refine Subset.antisymm ?_ (subset_inter hm.sub hcond.1)
        intro i hi
        by_contra hn
        exact disjoint_left.mp hcond.2
          (mem_sdiff.mpr ⟨(mem_inter.mp hi).1,hn⟩) (mem_inter.mp hi).2
      rw [heq R hnp]
    · simp [hcond]
  have hsize := hm.size
  rw [hcell, cell_formula τ _ _ disjoint_sdiff (by
    rw [union_sdiff_of_subset hm.sub]
    intro U _ hu
    exact hz U (by omega)), union_sdiff_of_subset hm.sub]
  have hme : moment τ E = τ ⟨E,he⟩ :=
    moment_member τ (shadow_ac _ _) ⟨E,he⟩
  rw [hme, heq ⟨E,he⟩ hne]

end VCShadow
