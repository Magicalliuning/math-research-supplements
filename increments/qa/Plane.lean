import Geometry
noncomputable section
namespace Paired
open Module Submodule
open scoped RealInnerProductSpace Classical
variable {I J : Type} [Fintype I] [Fintype J] {A : Tab I}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {x : J → E}

/- A line through two points of a sphere has no third intersection. -/
omit [FiniteDimensional ℝ E] in
theorem line_sphere {w v : E} {t : ℝ} (nv : v ≠ 0)
    (a : ‖w + v‖^2 = ‖w‖^2) (b : ‖w + t • v‖^2 = ‖w‖^2) : t = 0 ∨ t = 1 := by
  rw [norm_add_sq_real] at a
  rw [norm_add_sq_real,inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at b
  have p : t * (t-1) * ‖v‖^2 = 0 := by linear_combination b - t*a
  have q := (mul_eq_zero.mp p).resolve_right (pow_ne_zero _ (norm_ne_zero_iff.mpr nv))
  simpa [sub_eq_zero] using mul_eq_zero.mp q

theorem middle_dim (inj : Function.Injective x) (big : 3 ≤ numMid x)
    (k : J) (pk : middle x k) : 2 ≤ affineDim x (middle x) k := by
  let Z := {i // middle x i}
  let K : Z := ⟨k,pk⟩
  change 3 ≤ Fintype.card Z at big
  obtain ⟨i,ik⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card Z) K
  have ne : i.val ≠ k := fun q => ik (Subtype.ext q)
  let v := x i.val - x k
  have nv : v ≠ 0 := sub_ne_zero.mpr (inj.ne ne)
  let S := span ℝ (Set.range (fun j : Z => x j.val - x k))
  change 2 ≤ finrank ℝ S
  by_contra small
  have s : (ℝ ∙ v) ≤ S := span_le.mpr (Set.singleton_subset_iff.mpr (subset_span ⟨i,rfl⟩))
  have eq := Submodule.eq_of_le_of_finrank_le s (by rw [finrank_span_singleton nv]; omega)
  have every (j : Z) : j = K ∨ j = i := by
    have m : x j.val - x k ∈ S := subset_span ⟨j,rfl⟩
    rw [← eq,mem_span_singleton] at m
    obtain ⟨t,ht⟩ := m
    have a : ‖x k - center x + v‖^2 = ‖x k - center x‖^2 := by
      rw [show x k - center x + v = x i.val - center x by unfold v; abel]
      exact i.property.trans pk.symm
    have b : ‖x k - center x + t • v‖^2 = ‖x k - center x‖^2 := by
      rw [ht,show x k - center x + (x j.val-x k) = x j.val - center x by abel]
      exact j.property.trans pk.symm
    rcases line_sphere nv a b with rfl|rfl
    · rw [zero_smul] at ht
      exact Or.inl (Subtype.ext (inj (sub_eq_zero.mp ht.symm)))
    · rw [one_smul] at ht
      exact Or.inr (Subtype.ext (inj (sub_left_inj.mp ht.symm)))
  let f : Z → Bool := fun j => decide (j = i)
  obtain ⟨j,l,jl,q⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp; omega)
  rcases every j with rfl|rfl <;> rcases every l with rfl|rfl <;> simp_all [f]

theorem plane (dim : finrank ℝ E = 2) (n : 7 ≤ Fintype.card J)
    (e : I ≃ J) [LinearOrder I] (a : Good A) (na : ¬AddTable A) (ua : Uneven A)
    (inj : Function.Injective x) (v : varied x) (g : Equiv.Perm I) (h : Equiv.Perm J) :
    Preserves A (dist2 x) g h ↔ Fix A g ∧ Fix (dist2 x) h := by
  refine ⟨fun p => ?_,fun w => (original a (distGood x) g h).mpr (fixed w.1 w.2)⟩
  by_contra bad
  obtain ⟨lower,upper⟩ := theorem4 (by omega) e a na ua inj v p bad
  have big : 3 ≤ numMid x := by omega
  have pos : 0 < Fintype.card {i // middle x i} := lt_of_lt_of_le (by decide : 0 < 3) big
  obtain ⟨⟨k,hk⟩⟩ := Fintype.card_pos_iff.mp pos
  have := middle_dim inj big k hk
  have := upper k hk
  have := mid_lt x (by omega) v
  omega
end Paired
#check @Paired.theorem4
#check @Paired.plane
#print axioms Paired.theorem4
#print axioms Paired.plane
#print axioms Paired.gram_bound
