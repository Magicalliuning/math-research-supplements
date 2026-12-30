import ExtremeMetric
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
A separating family of homogeneous scalar tests can be replaced by a square
subsystem. The active indices can be selected from the original labels.
-/
noncomputable section
namespace V13.Orbit.Extreme
open Set Submodule Module
variable {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem squareRows (P : ι → Prop) (g : ι → V →ₗ[ℝ] ℝ) {k : ℕ}
    (dim : finrank ℝ V = k)
    (sep : ∀ x, (∀ i, P i → g i x = 0) → x=0) :
    ∃ f : Fin k ↪ ι, (∀ j, P (f j)) ∧
      ∀ x, (∀ j, g (f j) x = 0) → x=0 := by
  classical
  let G : {i // P i} → Module.Dual ℝ V := fun i => g i.val
  obtain ⟨κ,a,ha,sp,ind⟩ := exists_linearIndependent' ℝ G
  let _ := Fintype.ofInjective a ha
  have bot : (span ℝ (range G)).dualCoannihilator = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    have all : ∀ l ∈ range G, l x = 0 := by
      change x ∈ (↑(span ℝ (range G)).dualCoannihilator : Set V) at hx
      rwa [coe_dualCoannihilator_span] at hx
    exact (Submodule.mem_bot (R:=ℝ)).mpr (sep x fun i hi => all _ ⟨⟨i,hi⟩,rfl⟩)
  have card : Fintype.card κ = k := by
    have c := Subspace.finrank_add_finrank_dualCoannihilator_eq (span ℝ (range G))
    rw [bot,finrank_bot,add_zero,← sp,finrank_span_eq_card ind,dim] at c
    exact c
  let e : Fin k ≃ κ := Fintype.equivOfCardEq ((Fintype.card_fin k).trans card.symm)
  refine ⟨⟨fun j => (a (e j)).val,Subtype.val_injective.comp (ha.comp e.injective)⟩,
    fun j => (a (e j)).property,fun x hit => ?_⟩
  have h : x ∈ (↑(span ℝ (range (G ∘ a))).dualCoannihilator : Set V) := by
    rw [coe_dualCoannihilator_span]
    rintro l ⟨i,rfl⟩
    obtain ⟨j,rfl⟩ := e.surjective i
    exact hit j
  rw [sp,bot] at h
  exact (Submodule.mem_bot (R:=ℝ)).mp h

theorem traceFreeDim : finrank ℝ (LinearMap.ker tr) = 5 := by
  have nz : tr ≠ 0 := by
    intro eq
    have q := trPositive positiveEye
    rw [eq,LinearMap.zero_apply] at q
    exact lt_irrefl _ q
  have c := Module.Dual.finrank_ker_add_one_of_ne_zero nz
  rw [show finrank ℝ Six = 6 by simp [Six]] at c
  omega

/-- A choice of five non-root steps determines a unique trace-one metric
by linear equations. All unused inequalities are retained. -/
def pinned (v : ι → E) (r : ι) (p : ι → ι) (z : Six) :=
  ∃ f : Fin 5 ↪ ι, (∀ j, tightAt v r p z (f j)) ∧
    ∀ y : Six, tr y = 1 → (∀ j, testRow v p (f j) y = 0) → y=z

variable {v : ι → E} {r : ι} {p : ι → ι} {z : Six}

theorem fiveTight (m : extremal v r p z) (pos : z ∈ positiveMetrics) : pinned v r p z := by
  let g := fun i => (testRow v p i).comp (LinearMap.ker tr).subtype
  have sep (x : LinearMap.ker tr) (hx : ∀ i, tightAt v r p z i → g i x = 0) : x = 0 :=
    Subtype.ext (rigidPD m pos x.val x.property hx)
  obtain ⟨f,tight,unique⟩ := squareRows _ _ traceFreeDim sep
  refine ⟨f,tight,fun y hy hit => ?_⟩
  have h : y-z ∈ LinearMap.ker tr := by rw [LinearMap.mem_ker,map_sub,hy,m.1.1,sub_self]
  have e := unique ⟨y-z,h⟩ (fun j => by
    change testRow v p (f j) (y-z) = 0
    rw [map_sub,hit,(tight j).2,sub_self])
  exact sub_eq_zero.mp (congrArg Subtype.val e)

end V13.Orbit.Extreme

#print axioms V13.Orbit.Extreme.squareRows
#print axioms V13.Orbit.Extreme.fiveTight
