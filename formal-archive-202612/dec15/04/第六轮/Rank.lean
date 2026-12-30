import Mathlib

namespace Smith04
open Module LinearMap
set_option maxHeartbeats 450000

/-- An injected family and a full-row-rank test matrix annihilating it
    require the sum of their sizes to fit the ambient dimension. -/
theorem budget {K : Type*} [Field K] {a b n : ℕ}
    (X : (Fin a → K) →ₗ[K] (Fin n → K)) (Y : (Fin n → K) →ₗ[K] (Fin b → K))
    (hx : Function.Injective X) (hy : Function.Surjective Y) (ho : Y.comp X = 0) :
    a + b ≤ n := by
  have h := Submodule.finrank_mono (LinearMap.range_le_ker_iff.mpr ho)
  rw [LinearMap.finrank_range_of_inj hx, finrank_pi, Fintype.card_fin] at h
  have hb := Y.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hy] at hb
  simp only [finrank_top, finrank_pi, Fintype.card_fin] at hb
  omega

theorem obstruction {K : Type*} [Field K]
    (X : (Fin 13 → K) →ₗ[K] (Fin 25 → K)) (Y : (Fin 25 → K) →ₗ[K] (Fin 13 → K))
    (hx : Function.Injective X) (hy : Function.Surjective Y) :
    Y.comp X ≠ 0 := by
  intro ho
  have := budget X Y hx hy ho
  omega

/-- If all non-fixed coefficients vanish, the fixed unit column
    detects every nonzero coefficient vector. -/
theorem fixed_slot {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (a t : I → K) (j : I) (ha : a j ≠ 0)
    (ht : ∀ i, i ≠ j → t i = 0) (he : ∑ i, a i * t i = 0) :
    t = 0 := by
  rw [Finset.sum_eq_single j] at he
  · funext i
    by_cases hij : i = j
    · subst i
      exact (mul_eq_zero.mp he).resolve_left ha
    · exact ht i hij
  · intro i _ hi
    rw [ht i hi, mul_zero]
  · simp

/-- The two possible dimensions for the pairing on defect spaces. -/
theorem profile (n r i j ai bj : ℕ) (hi : i ≤ 13) (hj : j ≤ 13)
    (ha : ai ≤ r) (hb : bj ≤ r) (hs : i+j+n ≤ 27)
    (h : 0 < ai → 0 < bj → r < ai + bj → (14-i)+(14-j) ≤ n) :
    ai + bj ≤ r := by omega

/-- Supplement the first family by q vectors that the second family
    annihilates, separated from the first by a q-row test P. -/
theorem refined_budget {K : Type*} [Field K] {a b n q : ℕ}
    (X : (Fin a → K) →ₗ[K] (Fin n → K)) (Y : (Fin n → K) →ₗ[K] (Fin b → K))
    (P : (Fin n → K) →ₗ[K] (Fin q → K)) (Q : (Fin q → K) →ₗ[K] (Fin n → K))
    (hx : Function.Injective X) (hy : Function.Surjective Y)
    (hp : Function.Injective (P.comp Q)) (hpx : ∀ x, P (X x) = 0)
    (hyx : ∀ x, Y (X x) = 0) (hyq : ∀ u, Y (Q u) = 0) : a + b + q ≤ n := by
  let Z := X.coprod Q
  have hz : Function.Injective Z := by
    rintro ⟨x,u⟩ ⟨y,v⟩ h
    change X x + Q u = X y + Q v at h
    have he : u = v := by
      apply hp
      change P (Q u) = P (Q v)
      simpa only [map_add, hpx, zero_add] using congrArg P h
    subst v
    exact Prod.ext (hx (add_right_cancel h)) rfl
  have ho : Y.comp Z = 0 := by
    apply LinearMap.ext
    rintro ⟨x,u⟩
    change Y (X x + Q u) = 0
    rw [map_add, hyx, hyq, add_zero]
  have h := Submodule.finrank_mono (LinearMap.range_le_ker_iff.mpr ho)
  rw [LinearMap.finrank_range_of_inj hz, Module.finrank_prod] at h
  have hb := Y.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hy] at hb
  simp only [finrank_top, finrank_pi, Fintype.card_fin] at h hb
  omega

theorem gap_test (A B r a b : ℕ) (ha : A < 4*a) (hb : B ≤ 4*b)
    (h : 4*(a+b) ≤ r) (hp : r ≤ A+B) : False := by omega

#print axioms budget
#print axioms obstruction
#print axioms fixed_slot
#print axioms profile
#print axioms refined_budget
#print axioms gap_test
end Smith04
