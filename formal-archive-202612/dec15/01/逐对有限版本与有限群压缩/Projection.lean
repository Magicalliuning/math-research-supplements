import Mathlib

namespace E86Group

open scoped RealInnerProductSpace
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem energy_step (x y : E) (ho : ⟪x,y-x⟫ = 0) :
    ‖y-x‖^2 = ‖y‖^2-‖x‖^2 := by
  have h := norm_add_sq_real x (y-x)
  rw [ho, show x+(y-x)=y by abel] at h
  linarith

theorem projection_error (x y z : E) (Q : E →ₗ[ℝ] E)
    (ho : ⟪x,y-x⟫ = 0) (he : Q z = Q y) (hc : ∀ t, ‖Q t‖ ≤ ‖t‖) :
    ‖Q (z-x)‖^2 ≤ ‖y‖^2-‖x‖^2 := by
  rw [map_sub, he, ← map_sub, ← energy_step x y ho]
  exact pow_le_pow_left₀ (norm_nonneg _) (hc _) _

theorem telescoping_limit (t : ℝ) (u : ℕ → ℝ) (n : ℕ)
    (hs : ∀ j < n, t ≤ u (j+1) - u j) (hz : 0 ≤ u 0) (hu : u n ≤ 1) :
    n*t ≤ 1 := by
  have h := Finset.sum_le_sum (s := Finset.range n)
    (fun j hj => hs j (Finset.mem_range.mp hj))
  rw [Finset.sum_range_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  linarith

theorem exact_after_cover (P A Q J : E →ₗ[ℝ] E) (x : E)
    (cover : P (A (Q x)) = J x) (restrict : ∀ z, P (A z) = P z) :
    P x - J x = P (x-Q x) := by
  rw [map_sub, ← cover, restrict]

theorem residual_norm (P : E →ₗ[ℝ] E) (x y : E) (t : ℝ)
    (hc : ∀ z, ‖P z‖ ≤ ‖z‖) (h : ‖x-y‖^2 ≤ t) :
    ‖P x - P y‖^2 ≤ t := by
  rw [← map_sub]
  exact (pow_le_pow_left₀ (norm_nonneg _) (hc _) _).trans h
end

theorem score_high (a D t e : ℝ) (ha : 3*e/4 < a) (ht : D*t < e/4) :
    e/2 < a-D*t := by linarith

section
variable {G Γ α κ : Type*} [Group G] [Group Γ]

def column_group (ev : α → G →* Γ) (x y : α) : Subgroup G where
  carrier := {g | ev x g = ev y g}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change ev x a = ev y a at ha
    change ev x b = ev y b at hb
    change ev x (a*b) = ev y (a*b)
    rw [map_mul, map_mul, ha, hb]
  inv_mem' := by
    intro a ha
    change ev x a = ev y a at ha
    change ev x (a⁻¹) = ev y (a⁻¹)
    rw [map_inv, map_inv, ha]

theorem column_same (ev : α → G →* Γ) (gen : κ → G) (x y : α)
    (h : ∀ k, ev x (gen k) = ev y (gen k)) (g : G)
    (hg : g ∈ Subgroup.closure (Set.range gen)) : ev x g = ev y g := by
  have hs : Set.range gen ⊆ (column_group ev x y : Set G) := by
    rintro _ ⟨k,rfl⟩
    exact h k
  exact Subgroup.mem_closure.mp hg (column_group ev x y) hs

theorem bounded_image [Fintype Γ] [Fintype κ] (ev : α → G →* Γ)
    (sep : ∀ g h, (∀ x, ev x g = ev x h) → g = h) (gen : κ → G)
    [Fintype ↥(Subgroup.closure (Set.range gen))] :
    Fintype.card ↥(Subgroup.closure (Set.range gen)) ≤
      Fintype.card Γ ^ (Fintype.card Γ ^ Fintype.card κ) := by
  classical
  let col : α → (κ → Γ) := fun x k => ev x (gen k)
  let H := Subgroup.closure (Set.range gen)
  let code : H → ((κ → Γ) → Γ) := fun g u =>
    if hu : ∃ x, col x = u then ev (Classical.choose hu) g.val else 1
  have recov (g : H) (x : α) : code g (col x) = ev x g.val := by
    have he : ∃ y, col y = col x := ⟨x,rfl⟩
    dsimp only [code]
    rw [dif_pos he]
    exact column_same ev gen _ x (fun k => congrFun (Classical.choose_spec he) k) g.val g.property
  have hinj : Function.Injective code := by
    intro g h hh
    apply Subtype.ext
    apply sep
    intro x
    rw [← recov g x, ← recov h x, hh]
  simpa only [Fintype.card_fun] using Fintype.card_le_of_injective code hinj
end

theorem finite_orbit {G X : Type*} [Group G] [MulAction G X]
    (p x y : X) (a b : G) (h : a • p = b • p) (h' : a • x = b • y) :
    ∃ g : G, g • p = p ∧ g • x = y := by
  refine ⟨b⁻¹*a, ?_, ?_⟩
  · rw [mul_smul, h, inv_smul_smul]
  · rw [mul_smul, h', inv_smul_smul]

theorem conditional_cost (δ c D u v p : ℝ)
    (hd : 0 < δ) (hD : 0 < D) (hc : 4*D*c=δ) (hp : 1/2+δ ≤ p)
    (hu : u ≤ c) (hv : v ≤ c) : δ < 2*p-1-D*(u+v) := by
  nlinarith [mul_le_mul_of_nonneg_left hu hD.le,mul_le_mul_of_nonneg_left hv hD.le]

theorem balance_case (q a b : ℝ) (h : a+b=2*q) : |(a+b)/2-q|=0 := by
  rw [h, show 2*q/2-q=0 by ring, abs_zero]

theorem nonzero_average {ι : Type*} (S : Finset ι) (f : ι → ℝ) (x y : ℝ)
    (h : (∑ i ∈ S, f i) ≠ 0) (he : ∑ i ∈ S, f i*x = ∑ i ∈ S, f i*y) :
    x=y := by
  rw [← Finset.sum_mul, ← Finset.sum_mul] at he
  exact mul_left_cancel₀ h he
end E86Group

#print axioms E86Group.energy_step
#print axioms E86Group.projection_error
#print axioms E86Group.telescoping_limit
#print axioms E86Group.exact_after_cover
#print axioms E86Group.residual_norm
#print axioms E86Group.score_high
#print axioms E86Group.column_group
#print axioms E86Group.column_same
#print axioms E86Group.bounded_image
#print axioms E86Group.finite_orbit
#print axioms E86Group.conditional_cost
#print axioms E86Group.balance_case
#print axioms E86Group.nonzero_average
