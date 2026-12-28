import BabaiSeressConjugacyProfiles
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Linear combinations of actual short conjugacy discrepancies with prescribed marks -/

namespace BabaiSeressDiscrepancySpan

open Equiv Equiv.Perm Finset Function Submodule Module BabaiSeressDiameterTransfer
  BabaiSeressConjugacyProfiles BabaiSeressMarkedObservations
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X] {S : Set (Alt X)}

def graph (K : Type*) [Field K] (a : Alt X) (t : X × X) : K := if a.val t.1=t.2 then 1 else 0

/-- The number of summands is bounded by the dimension of the output
matrices. Prescribing marked images increases only the individual word cost. -/
theorem graph_combination (K : Type*) [Field K] (gen : Subgroup.closure S=⊤) (m : ℕ)
    (pin : Fin m → X) (d e u : Alt X) :
    ∃ l≤Fintype.card X^2, ∃ (h : Fin l → Alt X) (c : Fin l → K),
      (∀ i, Short S (Fintype.card X^(m+2)) (h i) ∧ ∀ j, (h i).val (pin j)=u.val (pin j)) ∧
      (∑ i, c i • graph K (errorWord d e (h i)))=graph K (errorWord d e u) := by
  classical
  let Z := (Fin m → X) × (X × X)
  let V := Z → K
  let v (g : Alt X) (t : Z) : K :=
    if g • t.1=pin ∧ d.val (g.val t.2.1)=g.val (e.val t.2.2) then 1 else 0
  let shift (h : Alt X) : V →ₗ[K] V :=
    { toFun := fun f t => f (h • t.1,h.val t.2.1,e.val.symm (h.val (e.val t.2.2)))
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have right (h g : Alt X) : shift h (v g)=v (g*h) := by
    funext t; simp only [shift,v,LinearMap.coe_mk,AddHom.coe_mk,Equiv.apply_symm_apply,
      Subgroup.coe_mul,mul_apply,mul_smul]
  let proj : V →ₗ[K] ((X × X) → K) :=
    { toFun := fun f t => f (u • pin,t), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have rel (g : Alt X) (t : X × X) :
      (errorWord d e g⁻¹).val t.1=t.2 ↔ d.val (g.val t.1)=g.val (e.val t.2) := by
    change e.val.symm (g.val.symm (d.val (g.val t.1)))=t.2 ↔ _
    rw [Equiv.symm_apply_eq,Equiv.symm_apply_eq]
  let T : Set ((X × X) → K) := {A | ∃ h, Short S (Fintype.card X^(m+2)) h ∧
    (∀ j, h.val (pin j)=u.val (pin j)) ∧ graph K (errorWord d e h)=A}
  have localSpan : span K {b | ∃ g, Short S (finrank K V) g ∧ v g=b} ≤ (span K T).comap proj := by
    apply span_le.mpr
    rintro _ ⟨g,gc,rfl⟩
    change proj (v g)∈span K T
    by_cases ok : g • (u • pin)=pin
    · have matchPin (j : Fin m) : (g⁻¹).val (pin j)=u.val (pin j) := by
        have orig : g.val (u.val (pin j))=pin j := congrFun ok j
        exact g.val.symm_apply_eq.mpr orig.symm
      apply subset_span
      refine ⟨g⁻¹,?_,matchPin,?_⟩
      · apply short_mono _ (short_inv gc)
        simp [V,Z,Module.finrank_fintype_fun_eq_card,pow_add,sq]
      · funext t; change (if _ then _ else _)=(if _ then _ else _)
        simp only [ok,true_and,rel]
    · have z : proj (v g)=0 := by funext t; simp [proj,v,ok]
      rw [z]; exact zero_mem _
  have target : graph K (errorWord d e u)∈span K T := by
    have membership := localSpan (short_span gen v shift right u⁻¹)
    have eq : proj (v u⁻¹)=graph K (errorWord d e u) := by
      funext t
      have compare := rel u⁻¹ t
      rw [inv_inv] at compare
      simp [proj,v,graph,compare]
    exact eq ▸ (show proj (v u⁻¹)∈span K T from membership)
  obtain ⟨b,selected,cover,_⟩ := Submodule.exists_fun_fin_finrank_span_eq K T
  rw [←cover] at target
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp target
  choose h short pins values using selected
  refine ⟨_,(span K T).finrank_le.trans_eq (by simp [Module.finrank_fintype_fun_eq_card,sq]),
    h,c,fun i => ⟨short i,pins i⟩,?_⟩
  simpa only [values] using hc

end BabaiSeressDiscrepancySpan

#print axioms BabaiSeressDiscrepancySpan.graph_combination
