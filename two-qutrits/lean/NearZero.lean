import NearTrace
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Near
open Wave.Witness Wave.Edge Wave.Contact
noncomputable section

theorem each_zero {f : I3 → I3 → ℝ} (hn : ∀ i j, 0 ≤ f i j)
    (hs : ∑ i, ∑ j, f i j ≤ 0) (i j : I3) : f i j=0 := by
  have h (i) : 0 ≤ ∑ j, f i j := Finset.sum_nonneg fun j _ => hn i j
  have hx := Finset.single_le_sum (fun k _ => hn i k) (Finset.mem_univ j)
  have hy := Finset.single_le_sum (fun k _ => h k) (Finset.mem_univ i)
  exact le_antisymm (hx.trans (hy.trans hs)) (hn i j)

theorem off_zero {a : Shape} {H : Op} (ha : ShapeOK a) (h0 : a 0≠0) (h1 : a 1≠0)
    (hh : H.IsHermitian) (hk : H *ᵥ diagv a=0) (hr : Restricted a H) (ht : H.trace.re≤0)
    (i j : I3) : cost H i j=0 := by
  have z1 := each_zero (fun i j => mul_nonneg (cost_nn hr i j) (sq_nonneg (a j)))
    ((first_bound ha hh hk hr).trans ht) i j
  have z2 := each_zero (fun i j => mul_nonneg (cost_nn hr i j) (sq_nonneg (a i)))
    ((second_bound ha hh hk hr).trans ht) i j
  by_contra h
  have ei := sq_eq_zero_iff.mp ((mul_eq_zero.mp z2).resolve_left h)
  have ej := sq_eq_zero_iff.mp ((mul_eq_zero.mp z1).resolve_left h)
  have f (k : I3) (he : a k=0) : k=2 := by
    rcases index3 k with rfl|rfl|rfl
    · exact (h0 he).elim
    · exact (h1 he).elim
    · rfl
  exact h (by simp [cost,f i ei,f j ej])

theorem diag_zero {a : Shape} {H : Op} (ha : ShapeOK a)
    (hh : H.IsHermitian) (hk : H *ᵥ diagv a=0) (hr : Restricted a H) (ht : H.trace.re≤0)
    (ho : ∀ i j, cost H i j=0) : diagC H=0 := by
  have pd : (diagC H).PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg (herm_diagC hh)
    intro x
    refine Complex.nonneg_iff.mpr ⟨?_,?_⟩
    · have h := hr.averaged (align_shift ha x)
      change 0 ≤ qform (diagC H) x
      simpa [diagSum,ho,q_shift (herm_diagC hh) (kills hk)] using h
    · rw [← trace_form]
      exact trace_real (herm_diagC hh) (ket_pos _).isHermitian
  have h : (diagC H).trace.re ≤ 0 := by simpa [split_tr H,ho] using ht
  apply pd.trace_eq_zero_iff.mp
  exact Complex.ext (le_antisymm h (Complex.nonneg_iff.mp pd.trace_nonneg).1)
    (Complex.nonneg_iff.mp pd.trace_nonneg).2.symm

theorem restricted_zero {a : Shape} {H : Op} (ha : ShapeOK a) (h0 : a 0≠0) (h1 : a 1≠0)
    (hh : H.IsHermitian) (hk : H *ᵥ diagv a=0) (hr : Restricted a H) (ht : H.trace.re≤0)
    {x y : Col} (he : align a x y=0) : star (tensorCol x y) ⬝ᵥ H *ᵥ tensorCol x y=0 := by
  have ho := off_zero ha h0 h1 hh hk hr ht
  have hd := diag_zero ha hh hk hr ht ho
  have e : diagSum H x y=0 := by simp [diagSum,hd,ho,qform]
  obtain ⟨u,w⟩ := hr.twist he
  rw [e,mul_zero] at w
  apply Complex.ext
  · exact le_antisymm w u
  · rw [← trace_form]
    exact (trace_real hh (ket_pos _).isHermitian).symm

end
end Wave.Near
#print axioms Wave.Near.off_zero
#print axioms Wave.Near.diag_zero
#print axioms Wave.Near.restricted_zero

