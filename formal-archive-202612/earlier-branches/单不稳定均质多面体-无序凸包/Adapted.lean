import Flatten

namespace Unordered
open Shadow Chord Ambient Border
noncomputable section

def dropZ (x : E) : Plane := (x 0,x 1)

theorem floor_drop (x : E) (h : x 2=0) : floorLinear (dropZ x) = x := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · exact h.symm

theorem floorInject : Function.Injective floorLinear :=
  fun _ _ h => congrArg dropZ h

variable {A : Set E} {q : E}

/-- A normal form with origin at the projected apex. -/
structure Adapted (A : Set E) (nc : ¬Collinear ℝ A) (q : E) where
  T : E ≃ᵃⁱ[ℝ] E
  S : Set Plane
  t : V
  high : 0<t.z
  tip : T q=vec t
  base : T '' A=floorLinear '' S
  proj : T (foot A nc q)=floorLinear (xy t.p)

theorem adapt (nc : ¬Collinear ℝ A) (off : q ∉ affineSpan ℝ A) :
    Nonempty (Adapted A nc q) := by
  let a := foot A nc q
  have h := normal nc off
  obtain ⟨R,H,B⟩ := stand h.1
  let T := (AffineIsometryEquiv.constVAdd ℝ E (-a)).trans R.toAffineIsometryEquiv
  have atX (x : E) : T x=R (x-a) := by
    change R (-a+x)=_
    rw [add_comm,sub_eq_add_neg]
  have atQ : T q = vertical ‖q-a‖ := (atX q).trans H
  let t := unpack (T q)
  refine ⟨T,dropZ '' (T '' A),t,?_,(recoverE _).symm,?_,?_⟩
  · change 0<T q 2
    rw [atQ]
    simpa [vertical] using (norm_pos_iff.mpr h.1)
  · rw [Set.image_image]
    symm
    apply Set.image_congr (g:=id) _ |>.trans (Set.image_id _)
    rintro _ ⟨x,hx,rfl⟩
    exact floor_drop _ (by rw [atX];exact B _ (h.2 _ hx))
  change T a=floorLinear (dropZ (T q))
  rw [atX a,sub_self,map_zero,atQ]
  have e : dropZ (vertical ‖q-a‖)=0 := by
    ext <;> simp [dropZ,vertical]
  rw [e,map_zero]

variable {nc : ¬Collinear ℝ A} (d : Adapted A nc q)

theorem Adapted.finite (h : A.Finite) : d.S.Finite := by
  have m := h.image d.T
  rw [d.base] at m
  exact Set.Finite.of_finite_image m floorInject.injOn

theorem Adapted.dimension : full d.S := by
  apply fromDim
  intro line
  obtain ⟨a,v,h⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp line
  apply nc
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨d.T.symm (floorLinear a),d.T.symm.linearIsometryEquiv (floorLinear v),?_⟩
  intro x hx
  have e : d.T x ∈ floorLinear '' d.S := d.base ▸ Set.mem_image_of_mem d.T hx
  obtain ⟨w,hw,eq⟩ := e
  obtain ⟨r,u⟩ := h w hw
  refine ⟨r,?_⟩
  change w=r • v + a at u
  rw [u,map_add,map_smul] at eq
  rw [← map_smul,← d.T.symm.map_vadd]
  change x=d.T.symm (_ + _)
  rw [eq,d.T.symm_apply_apply]

theorem Adapted.hull : d.T '' convexHull ℝ A=floorLinear '' convexHull ℝ d.S := by
  rw [rigidHull,d.base,floorLinear.image_convexHull]

theorem Adapted.inside :
    foot A nc q ∈ convexHull ℝ A ↔ xy d.t.p ∈ convexHull ℝ d.S := by
  rw [← d.T.injective.mem_set_image (s:=convexHull ℝ A),d.hull,d.proj,
    floorInject.mem_set_image]

theorem Adapted.solid :
    convexHull ℝ (insert q A) = d.T.symm '' body d.S d.t := by
  have h : d.T '' convexHull ℝ (insert q A) = body d.S d.t := by
    rw [rigidHull,Set.image_insert_eq,d.base,d.tip];rfl
  rw [← h,Set.image_image]
  simp

end
end Unordered
