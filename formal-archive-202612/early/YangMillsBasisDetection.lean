import YangMillsInfrared
import Mathlib

namespace YangMillsBasisDetection
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Set
noncomputable section
variable {g : GaugeGroup} {C : WilsonFamily g}

/-- One finite basis from each engineering degree; its index set is
a countable dependent union of finite types. -/
def basisLabel (T : Hierarchy C) (d : ℕ) (i : Fin (Module.finrank ℂ (T.Field d))) :
    T.labels.carrier := T.toLabel d (Module.finBasis ℂ (T.Field d) i)

def letters (T : Hierarchy C) : Set T.labels.carrier :=
  {a | ∃ d i, basisLabel T d i = a}

theorem letters_countable (T : Hierarchy C) : (letters T).Countable := by
  let f := fun z : (Σ d : ℕ, Fin (Module.finrank ℂ (T.Field d))) => basisLabel T z.1 z.2
  have eqn : letters T = range f := by
    ext a
    constructor
    · rintro ⟨d,i,h⟩; exact ⟨⟨d,i⟩,h⟩
    · rintro ⟨⟨d,i⟩,h⟩; exact ⟨d,i,h⟩
  rw [eqn]
  exact countable_range f

/-- Each word is in the *algebraic* span of words using only the basis
letters. All factors act on the actual common field domain of T. -/
theorem word_span (T : Hierarchy C) (R : T.Reconstructed)
    (w : List (T.labels.carrier × YangMills.TestFunction)) :
    T.theory.fields.vector w ∈ Submodule.span ℂ
      {v : T.theory.fields.domain | ∃ u : List (T.labels.carrier × YangMills.TestFunction),
        (∀ x ∈ u, x.1 ∈ letters T) ∧ T.theory.fields.vector u=v} := by
  classical
  let F := T.theory.fields
  let G : Set F.domain := {v | ∃ u : List (T.labels.carrier × YangMills.TestFunction),
    (∀ x ∈ u, x.1 ∈ letters T) ∧ F.vector u=v}
  let V := Submodule.span ℂ G
  change F.vector w ∈ V
  have stable (a : T.labels.carrier) (ha : a∈letters T) (f : YangMills.TestFunction) :
      V ≤ V.comap (F.field a f) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    change F.field a f (F.vector u) ∈ V
    apply Submodule.subset_span
    refine ⟨(a,f)::u,?_,rfl⟩
    intro x mem
    rcases List.mem_cons.mp mem with h | h
    · simpa only [h] using ha
    · exact hu x h
  induction w with
  | nil =>
    apply Submodule.subset_span
    exact ⟨[],by simp,rfl⟩
  | cons x u ih =>
    obtain ⟨a,f⟩ := x
    obtain ⟨⟨d,h⟩,ha⟩ := R.covers a
    let b := Module.finBasis ℂ (T.Field d)
    have expansion : a = ∑ i, b.repr h i • basisLabel T d i := by
      calc
        a = T.toLabel d h := ha.symm
        _ = T.toLabel d (∑ i, b.repr h i • b i) := congrArg _ (b.sum_repr h).symm
        _ = _ := by simp only [map_sum,map_smul,basisLabel,b]
    change F.field a f (F.vector u) ∈ V
    rw [expansion]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (stable _ ⟨d,i,rfl⟩ f ih)

/-- A common physical window may be checked with just this fixed list of
label generators, for words of arbitrary length and arbitrary tests. -/
theorem projection_iff (T : Hierarchy C) (R : T.Reconstructed) (m : ℝ) :
    T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < m} = 0 ↔
    ∀ w : List (T.labels.carrier × YangMills.TestFunction), (∀ x∈w, x.1∈letters T) →
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < m}
        (T.theory.fields.vector w).1 = 0 := by
  let P := T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < m}
  constructor
  · intro h w _; rw [h]; rfl
  · intro h
    have hk : T.theory.fields.domain ≤ P.ker := by
      rw [R.wightman.w1.domain.cyclicVacuum, Submodule.span_le]
      rintro _ ⟨w,rfl⟩
      let K := (P.toLinearMap.comp T.theory.fields.domain.subtype).ker
      have subs : Submodule.span ℂ
          {v : T.theory.fields.domain | ∃ u : List (T.labels.carrier × YangMills.TestFunction),
            (∀ x ∈ u, x.1∈letters T) ∧ T.theory.fields.vector u=v} ≤ K := by
        apply Submodule.span_le.mpr
        rintro _ ⟨u,hu,rfl⟩
        exact h u hu
      exact subs (word_span T R w)
    apply ContinuousLinearMap.ext
    intro v
    exact closure_minimal (show (T.theory.fields.domain : Set T.H.carrier) ⊆ P.ker from hk)
      P.isClosed_ker (R.wightman.w1.domain.denseDomain v)

end
end YangMillsBasisDetection
