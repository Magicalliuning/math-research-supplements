import Anchor

open Set Module Submodule
noncomputable section
namespace V13.Orbit

variable {ι : Type} [Fintype ι] {v : ι → E}

theorem spans (h : Shape v) : span ℝ (range v) = ⊤ := by
  apply orthogonal_eq_bot_iff.mp
  apply eq_bot_iff.mpr
  intro u hu
  rw [Submodule.mem_bot]
  by_contra nz
  obtain ⟨i,lo⟩ := positiveSide h.body nz
  obtain ⟨j,hi⟩ := positiveSide h.body (neg_ne_zero.mpr nz)
  have z (k) : inner ℝ u (v k) = 0 := inner_left_of_mem_orthogonal
    (subset_span (mem_range_self _)) hu
  rw [spoke,inner_sub_right,z] at lo
  rw [inner_neg_left,spoke,inner_sub_right,z] at hi
  linarith

def std : Basis (Fin 3) ℝ E := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

theorem someTriple (h : Shape v) :
    ∃ f : Fin 3 → ι, std.det (v ∘ f) ≠ 0 := by
  classical
  obtain ⟨s,sub,hsp,ind⟩ := exists_linearIndependent ℝ (range v)
  let _ : Fintype s := ((finite_range v).subset sub).fintype
  rw [spans h] at hsp
  let b := Basis.mk ind (by rw [Subtype.range_coe];exact hsp.ge)
  have card : Fintype.card s = 3 := by
    rw [← Module.finrank_eq_card_basis b,finrank_euclideanSpace_fin]
  let e : s ≃ Fin 3 := Fintype.equivFinOfCardEq card
  have mem (i : Fin 3) : (b.reindex e) i ∈ range v := by
    rw [Basis.coe_reindex,Function.comp_apply]
    unfold b
    rw [Basis.mk_apply]
    exact sub (e.symm i).property
  choose f hf using mem
  have same : v ∘ f = ⇑(b.reindex e) := funext hf
  refine ⟨f,?_⟩
  rw [same]
  exact (std.is_basis_iff_det.mp ⟨(b.reindex e).linearIndependent,(b.reindex e).span_eq⟩).ne_zero

def axis (i : Fin 3) : E := WithLp.toLp 2 (Pi.single i (1:ℝ))

theorem fit (h : Shape v) : ∃ L : E ≃ₗ[ℝ] E,
    (∀ i, axis i ∈ range (L ∘ v)) ∧ ∀ i k, |L (v i) k| ≤ 1 := by
  classical
  obtain ⟨f,nz⟩ := someTriple h
  obtain ⟨p,_,maxp⟩ := Finset.exists_max_image Finset.univ
    (fun m : Fin 3 → ι => |std.det (v ∘ m)|) ⟨f,Finset.mem_univ _⟩
  have pos := (abs_pos.mpr nz).trans_le (maxp f (Finset.mem_univ _))
  obtain ⟨ind,sp⟩ := std.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (abs_pos.mp pos))
  let B := Basis.mk ind sp.ge
  let L := B.equivFun.trans (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 3 => ℝ)).symm.toLinearEquiv
  refine ⟨L,fun j => ⟨p j,?_⟩,fun i k => ?_⟩
  · have eq : B j = v (p j) := Basis.mk_apply ind sp.ge j
    rw [Function.comp_apply,← eq]
    change WithLp.toLp 2 (B.equivFun (B j)) = _
    simp [axis]
    ext l; by_cases he : j=l <;> simp [he,Ne.symm]
  have eq := congrArg (fun l : E →ₗ[ℝ] ℝ => l (v i))
    (std.det_smul_mk_coord_eq_det_update ind sp.ge k)
  change std.det (v ∘ p) * L (v i) k = std.det (Function.update (v ∘ p) k (v i)) at eq
  have bound := maxp (Function.update p k i) (Finset.mem_univ _)
  rw [Function.comp_update,← eq,abs_mul] at bound
  exact (mul_le_mul_iff_right₀ pos).mp (by simpa only [mul_one] using bound)

end V13.Orbit
