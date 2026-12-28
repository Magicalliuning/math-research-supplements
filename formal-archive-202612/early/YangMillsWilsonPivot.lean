import YangMillsPairedShift
import YangMillsHaarPacking

namespace YangMillsWilsonPivot
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsLinkDensity YangMillsWilsonLink YangMillsPlaquette YangMillsPairedShift
open YangMillsCycle YangMillsWilsonConditional MeasureTheory Set Filter
open scoped BigOperators Matrix.Norms.Frobenius
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

private theorem shift_ne (hl : 1 < l.val) (x : Site l) (i : Axis) :
    x + Pi.single i (1 : ZMod l.val) ≠ x := by
  let : Fact (1 < l.val) := ⟨hl⟩
  intro h
  have H := congrFun h i
  simp at H

private theorem face_form (hl : 1 < l.val) (U : Configuration g l) (e : Edge l) (p : Face l) :
    (∃ c : ℝ, ∀ z, cost (Function.update U e z) p = c) ∨
    ∃ (a b : g.image) (f : Bool), ∀ z, cost (Function.update U e z) p =
      penalty (a * (if f then z else z⁻¹) * b) := by
  obtain ⟨x,⟨⟨i,j⟩,lt⟩⟩ := p
  let a : Edge l := (x,i)
  let b : Edge l := (x+Pi.single i 1,j)
  let c : Edge l := (x+Pi.single j 1,i)
  let d : Edge l := (x,j)
  have ab : a ≠ b := fun h => lt.ne (congrArg Prod.snd h)
  have ac : a ≠ c := fun h => shift_ne hl x j (congrArg Prod.fst h).symm
  have ad : a ≠ d := fun h => lt.ne (congrArg Prod.snd h)
  have bc : b ≠ c := fun h => lt.ne (congrArg Prod.snd h).symm
  have bd : b ≠ d := fun h => shift_ne hl x i (congrArg Prod.fst h)
  have cd : c ≠ d := fun h => lt.ne (congrArg Prod.snd h)
  let v := fun z => Function.update U e z
  change (∃ r : ℝ, ∀ z, penalty (v z a * (v z b * ((v z c)⁻¹ * (v z d)⁻¹))) = r) ∨ _
  by_cases ea : a = e
  · subst e
    refine Or.inr ⟨1,U b*((U c)⁻¹*(U d)⁻¹),true,?_⟩
    intro z
    change penalty (Function.update U a z a * (Function.update U a z b *
      ((Function.update U a z c)⁻¹ * (Function.update U a z d)⁻¹))) = _
    simp [ab.symm, ac.symm, ad.symm]
  by_cases eb : b = e
  · subst e
    refine Or.inr ⟨U a,(U c)⁻¹*(U d)⁻¹,true,?_⟩
    intro z
    change penalty (Function.update U b z a * (Function.update U b z b *
      ((Function.update U b z c)⁻¹ * (Function.update U b z d)⁻¹))) = _
    simp [ab,bc.symm,bd.symm,mul_assoc]
  by_cases ec : c = e
  · subst e
    refine Or.inr ⟨U a*U b,(U d)⁻¹,false,?_⟩
    intro z
    change penalty (Function.update U c z a * (Function.update U c z b *
      ((Function.update U c z c)⁻¹ * (Function.update U c z d)⁻¹))) = _
    simp [ac,bc,cd.symm,mul_assoc]
  by_cases ed : d = e
  · subst e
    refine Or.inr ⟨U a*(U b*(U c)⁻¹),1,false,?_⟩
    intro z
    change penalty (Function.update U d z a * (Function.update U d z b *
      ((Function.update U d z c)⁻¹ * (Function.update U d z d)⁻¹))) = _
    simp [ad,bd,cd,mul_assoc]
  exact Or.inl ⟨penalty (U a*(U b*((U c)⁻¹*(U d)⁻¹))),fun z => by simp [v,ea,eb,ec,ed]⟩

/-- Quadratic second difference, uniform in the exterior of any Wilson pivot. -/
theorem action_pair (hl : 1 < l.val) (U : Configuration g l) (e : Edge l) (h u : g.image) :
    actionOnLink U e (h*u) + actionOnLink U e (h⁻¹*u) - 2*actionOnLink U e u ≤ 12*penalty h := by
  let V := Function.update U e
  have delta (z : g.image) : actionOnLink U e z - actionOnLink U e u =
      ∑ p ∈ neighborhood e, (cost (V z) p - cost (V u) p) :=
    action_diff _ _ e fun j hj => by simp [Function.update_of_ne hj]
  have pair (p : Face l) : (cost (V (h*u)) p-cost (V u) p) +
      (cost (V (h⁻¹*u)) p-cost (V u) p) ≤ 2*penalty h := by
    rcases face_form hl U e p with ⟨k,hk⟩ | ⟨a,b,f,hf⟩
    · dsimp only [V]; simp only [hk,sub_self,add_zero]
      exact mul_nonneg (by norm_num) (unitary_trace_cost_bounds h).1
    · dsimp only [V]; simp only [hf]
      linarith [staple_pair a b h u f]
  have bound := Finset.sum_le_sum (s := neighborhood e) (fun p _ => pair p)
  rw [Finset.sum_add_distrib, ← delta, ← delta, Finset.sum_const, nsmul_eq_mul] at bound
  have card : ((neighborhood e).card:ℝ) ≤ 6 := by exact_mod_cast neighborhood_card_le e
  have np : 0 ≤ penalty h := (unitary_trace_cost_bounds h).1
  nlinarith [mul_le_mul_of_nonneg_right card np]

/-- Packing in the actual one-link conditional Wilson density. -/
theorem conditional_packing (hl : 1 < l.val) (C : WilsonFamily g) (U : Configuration g l)
    (e : Edge l) {β b : ℝ} (hb : 0 ≤ β) {k : ℕ} (h : Fin k → g.image)
    (small : ∀ i, penalty (h i) ≤ b) {A : Set g.image} (hA : MeasurableSet A)
    (disj : Pairwise fun i j => Disjoint ((fun z => h i*z) '' A) ((fun z => h j*z) '' A))
    (disjInv : Pairwise fun i j => Disjoint ((fun z => (h i)⁻¹*z) '' A) ((fun z => (h j)⁻¹*z) '' A)) :
    (k:ℝ)*Real.exp (-6*β*b)*(∫ z in A, conditional C U e β z ∂C.haar) ≤ 1 := by
  let : CompactSpace g.image := YangMillsCut.compact_image g
  let : IsProbabilityMeasure C.haar := C.probability
  let : C.haar.IsHaarMeasure := C.invariantHaar
  let T := fun i => MeasurableEquiv.mulLeft (h i)
  let V := fun i => MeasurableEquiv.mulLeft (h i)⁻¹
  have pair (i : Fin k) (z : g.image) (_ : z ∈ A) :
      2*Real.exp (-6*β*b)*conditional C U e β z ≤ conditional C U e β (T i z)+conditional C U e β (V i z) := by
    have hh : actionOnLink U e (h i*z) + actionOnLink U e ((h i)⁻¹*z) - 2*actionOnLink U e z ≤ 12*b := by
      linarith [action_pair hl U e (h i) z, small i]
    have H := pair_weight hb hh
    rw [show -β*(12*b)/2 = -6*β*b by ring] at H
    unfold conditional density logWeight
    change _ * (Real.exp (-β*actionOnLink U e z) / _) ≤
      Real.exp (-β*actionOnLink U e (h i*z)) / _ + Real.exp (-β*actionOnLink U e ((h i)⁻¹*z)) / _
    rw [← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right H (integral_nonneg fun _ => (Real.exp_pos _).le)
  have H := YangMillsHaarPacking.paired_packing T V
    (fun i => measurePreserving_mul_left C.haar (h i)) (fun i => measurePreserving_mul_left C.haar (h i)⁻¹)
    hA disj disjInv (YangMillsResponse.compact_int _ (conditional_cont C U e β))
    (fun z => (conditional_pos C U e β z).le) pair
  rwa [conditional_one] at H

end
end YangMillsWilsonPivot
