import CentenoRemove

/-!
# Centeno's Four-Vertex Matrix Inequality — Complete Zero-Calculus Proof (`centeno.tex` §§3–4)

Completes `CentenoMatrix.lean`, `UniversalBpoly.lean`, and `CentenoRemove.lean` with a 100%
zero-calculus combinatorial proof of Sections 3–4 of Ignacio Bolívar Centeno (2026-12-28):

1. Linear/bilinear forms `rBv`, `rFv`, `rLv` and first-slot Cauchy–Schwarz combination (`eq:combine`).
2. Normalized vertex-removal lemmas (`lem:remove`, `lem:step`) directly from the 7 combinatorial
   identities in `CentenoRemove.lean`, with zero derivatives.
3. **`prop_real`** (`Proposition prop:real`): by strong induction on `Fintype.card V`,
   for every splitting `μ = ∑_{i : Fin k} z_i` with `z_i ≥ 0`, all `x, y : V`, and all `ξ : Fin k → ℝ`:
   ```
     0 ≤ rFv E z (indV x) (indV y) ξ   ∧
     (rLv E z (indV x) (indV y) ξ)^2 ≤ 2 * rM E μ x y * rFv E z (indV x) (indV y) ξ.
   ```
4. **`centeno_matrix_ineq`** (`Theorem thm:matrix`) & **`centeno_cor_used`** (`Corollary cor:used`):
   for every clean nonnegative graph `(V, E)` and nonnegative `a, b, c, d : V → ℝ`:
   ```
     0 ≤ (n_abc - ρ) * s^2 + (2 * ρ - σ - τ) * s * t + (n_abd - ρ) * t^2   (∀ s, t : ℝ)
   ```
   and hence `(2 * ρ - σ - τ)^2 ≤ 4 * (n_abc - ρ) * (n_abd - ρ)` and `0 ≤ n_abc + n_abd - σ - τ`.

Prepared by Liuning Peng (@Magicalliuning) with Antigravity.
-/

namespace ForestStability

open SimpleGraph BigOperators

section CentenoAlgebra

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertex indicator `e_x`. -/
def indV (x : V) : V → ℝ := fun v => if v = x then 1 else 0

/-- Centeno's weighted vector `r(ξ) = ∑_i ξ_i z_i`. -/
def rVec {k : Nat} (z : Fin k → V → ℝ) (ξ : Fin k → ℝ) : V → ℝ :=
  fun v => ∑ i : Fin k, ξ i * z i v

/-- Centeno's bilinear form `B_{xy}(ξ, ζ)` on `Fin k → ℝ` for vertex vectors `x, y : V → ℝ`. -/
noncomputable def rBv {k : Nat} (E : List (WEdge V)) (z : Fin k → V → ℝ)
    (x y : V → ℝ) (ξ ζ : Fin k → ℝ) : ℝ :=
  let μ : V → ℝ := fun v => ∑ i : Fin k, z i v
  rKv E μ (rVec z (fun i => ξ i * ζ i)) x y +
  rAv E μ x y (rVec z ξ) (rVec z ζ) -
  rAv E μ x (rVec z ξ) y (rVec z ζ)

/-- Centeno's quadratic form `F_{xy}(ξ) = B_{xy}(ξ, ξ)`. -/
noncomputable def rFv {k : Nat} (E : List (WEdge V)) (z : Fin k → V → ℝ)
    (x y : V → ℝ) (ξ : Fin k → ℝ) : ℝ :=
  rBv E z x y ξ ξ

/-- Centeno's linear form `l_{xy}(ξ) = B_{xy}(ξ, 1)`. -/
noncomputable def rLv {k : Nat} (E : List (WEdge V)) (z : Fin k → V → ℝ)
    (x y : V → ℝ) (ξ : Fin k → ℝ) : ℝ :=
  rBv E z x y ξ (fun _ => 1)

/-! ### Basic Linearity & Indicator Evaluation Lemmas -/

lemma rMv_indV_indV (E : List (WEdge V)) (μ : V → ℝ) (i j : V) :
    rMv E μ (indV i) (indV j) = rM E μ i j := by
  unfold rMv indV; simp [ite_mul, one_mul, zero_mul]

private lemma sum_indV_mul {α : Type*} [Fintype α] [DecidableEq α] (a : α) (f : α → ℝ) :
    ∑ x : α, indV a x * f x = f a := by
  simp [indV]

private lemma rMv_eq_nested (E : List (WEdge V)) (μ p q : V → ℝ) :
    rMv E μ p q = ∑ i : V, p i * ∑ j : V, q j * rM E μ i j := by
  unfold rMv; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring

private lemma r22v_eq_nested (E : List (WEdge V)) (μ p q r s : V → ℝ) :
    r22v E μ p q r s =
      ∑ i : V, p i * ∑ j : V, q j * ∑ k : V, r k * ∑ l : V, s l * r22 E μ i j k l := by
  unfold r22v
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

lemma rMv_sum_left (E : List (WEdge V)) (μ : V → ℝ) (p q : V → ℝ) :
    rMv E μ p q = ∑ i : V, p i * rMv E μ (indV i) q := by
  rw [rMv_eq_nested]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rMv_eq_nested, sum_indV_mul]

lemma rMv_sum_right (E : List (WEdge V)) (μ : V → ℝ) (p q : V → ℝ) :
    rMv E μ p q = ∑ j : V, q j * rMv E μ p (indV j) := by
  rw [rMv_symm, rMv_sum_left]; exact Finset.sum_congr rfl fun j _ => by rw [rMv_symm]

lemma r22v_sum1 (E : List (WEdge V)) (μ : V → ℝ) (p q r s : V → ℝ) :
    r22v E μ p q r s = ∑ i : V, p i * r22v E μ (indV i) q r s := by
  rw [r22v_eq_nested]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [r22v_eq_nested, sum_indV_mul]

lemma r22v_sum2 (E : List (WEdge V)) (μ : V → ℝ) (p q r s : V → ℝ) :
    r22v E μ p q r s = ∑ j : V, q j * r22v E μ p (indV j) r s := by
  have hL : r22v E μ p q r s =
      ∑ j : V, q j * ∑ i : V, p i * ∑ k : V, r k * ∑ l : V, s l * r22 E μ i j k l := by
    rw [r22v_eq_nested]; simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hL]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1; rw [r22v_eq_nested]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_indV_mul]

lemma r22v_indV (E : List (WEdge V)) (μ : V → ℝ) (i j k l : V) :
    r22v E μ (indV i) (indV j) (indV k) (indV l) = r22 E μ i j k l := by
  unfold r22v indV; simp [ite_mul, one_mul, zero_mul]

lemma r22_symm12 (E : List (WEdge V)) (μ : V → ℝ) (i j k l : V) :
    r22 E μ i j k l = r22 E μ j i k l := by
  unfold r22 r22Num; congr 1; refine Finset.sum_congr rfl fun F _ => ?_
  by_cases h : (fromEdgeSet (edgeSub E F)).IsAcyclic ∧
      (fromEdgeSet (edgeSub E F)).Reachable i j ∧
      (fromEdgeSet (edgeSub E F)).Reachable k l ∧
      ¬ (fromEdgeSet (edgeSub E F)).Reachable i k
  · have h' : (fromEdgeSet (edgeSub E F)).IsAcyclic ∧
        (fromEdgeSet (edgeSub E F)).Reachable j i ∧
        (fromEdgeSet (edgeSub E F)).Reachable k l ∧
        ¬ (fromEdgeSet (edgeSub E F)).Reachable j k :=
      ⟨h.1, h.2.1.symm, h.2.2.1, fun hjk => h.2.2.2 (h.2.1.trans hjk)⟩
    rw [if_pos h, if_pos h', compOf_eq_iff.mpr h.2.1]
  · rw [if_neg h, if_neg]; intro h'
    exact h ⟨h'.1, h'.2.1.symm, h'.2.2.1, fun hik => h'.2.2.2 (h'.2.1.trans hik)⟩

lemma r22_symm34 (E : List (WEdge V)) (μ : V → ℝ) (i j k l : V) :
    r22 E μ i j k l = r22 E μ i j l k := by
  unfold r22 r22Num; congr 1; refine Finset.sum_congr rfl fun F _ => ?_
  by_cases h : (fromEdgeSet (edgeSub E F)).IsAcyclic ∧
      (fromEdgeSet (edgeSub E F)).Reachable i j ∧
      (fromEdgeSet (edgeSub E F)).Reachable k l ∧
      ¬ (fromEdgeSet (edgeSub E F)).Reachable i k
  · have h' : (fromEdgeSet (edgeSub E F)).IsAcyclic ∧
        (fromEdgeSet (edgeSub E F)).Reachable i j ∧
        (fromEdgeSet (edgeSub E F)).Reachable l k ∧
        ¬ (fromEdgeSet (edgeSub E F)).Reachable i l :=
      ⟨h.1, h.2.1, h.2.2.1.symm, fun hil => h.2.2.2 (hil.trans h.2.2.1.symm)⟩
    rw [if_pos h, if_pos h', compOf_eq_iff.mpr h.2.2.1]
  · rw [if_neg h, if_neg]; intro h'
    exact h ⟨h'.1, h'.2.1, h'.2.2.1.symm, fun hik => h'.2.2.2 (hik.trans h'.2.2.1.symm)⟩

lemma r22_swap (E : List (WEdge V)) (μ : V → ℝ) (i j k l : V) :
    r22 E μ i j k l = r22 E μ k l i j := by
  unfold r22 r22Num; congr 1; refine Finset.sum_congr rfl fun F _ => ?_
  by_cases h : (fromEdgeSet (edgeSub E F)).IsAcyclic ∧
      (fromEdgeSet (edgeSub E F)).Reachable i j ∧
      (fromEdgeSet (edgeSub E F)).Reachable k l ∧
      ¬ (fromEdgeSet (edgeSub E F)).Reachable i k
  · have h' : (fromEdgeSet (edgeSub E F)).IsAcyclic ∧
        (fromEdgeSet (edgeSub E F)).Reachable k l ∧
        (fromEdgeSet (edgeSub E F)).Reachable i j ∧
        ¬ (fromEdgeSet (edgeSub E F)).Reachable k i :=
      ⟨h.1, h.2.2.1, h.2.1, fun hki => h.2.2.2 hki.symm⟩
    have her : ((compSets (edgeSub E F)).erase (compOf (edgeSub E F) i)).erase (compOf (edgeSub E F) k) =
        ((compSets (edgeSub E F)).erase (compOf (edgeSub E F) k)).erase (compOf (edgeSub E F) i) := by
      ext C; simp [and_left_comm]
    rw [if_pos h, if_pos h', her]
  · rw [if_neg h, if_neg]; intro h'
    exact h ⟨h'.1, h'.2.2.1, h'.2.1, fun hik => h'.2.2.2 hik.symm⟩

lemma r22_self_zero (E : List (WEdge V)) (μ : V → ℝ) (x j l : V) :
    r22 E μ x j x l = 0 := by
  unfold r22 r22Num
  have hz : ∑ F : Finset (Fin E.length), @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧
      (fromEdgeSet (edgeSub E F)).Reachable x j ∧ (fromEdgeSet (edgeSub E F)).Reachable x l ∧
      ¬ (fromEdgeSet (edgeSub E F)).Reachable x x) (Classical.propDecidable _)
      (edgeWeight E F * ∏ C ∈ ((compSets (edgeSub E F)).erase (compOf (edgeSub E F) x)).erase
        (compOf (edgeSub E F) x), compWeight μ C) 0 = 0 :=
    Finset.sum_eq_zero fun F _ => by rw [if_neg (fun h => h.2.2.2 .rfl)]
  rw [hz, zero_div]

lemma rAv_sum1 (E : List (WEdge V)) (μ : V → ℝ) (p q r s : V → ℝ) :
    rAv E μ p q r s = ∑ i : V, p i * rAv E μ (indV i) q r s := by
  unfold rAv
  rw [rMv_sum_left E μ p q, r22v_sum1 E μ p q r s, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma rAv_sum2 (E : List (WEdge V)) (μ : V → ℝ) (p q r s : V → ℝ) :
    rAv E μ p q r s = ∑ j : V, q j * rAv E μ p (indV j) r s := by
  rw [rAv_symm12, rAv_sum1]; exact Finset.sum_congr rfl fun j _ => by rw [rAv_symm12]

lemma rAv_sum3 (E : List (WEdge V)) (μ : V → ℝ) (p q r s : V → ℝ) :
    rAv E μ p q r s = ∑ k : V, r k * rAv E μ p q (indV k) s := by
  rw [rAv_swap, rAv_sum1]; exact Finset.sum_congr rfl fun k _ => by rw [rAv_swap]

lemma rAv_sum4 (E : List (WEdge V)) (μ : V → ℝ) (p q r s : V → ℝ) :
    rAv E μ p q r s = ∑ l : V, s l * rAv E μ p q r (indV l) := by
  rw [rAv_symm34, rAv_sum3]; exact Finset.sum_congr rfl fun l _ => by rw [rAv_symm34]

lemma rKv_sum_left (E : List (WEdge V)) (μ : V → ℝ) (s p q : V → ℝ) :
    rKv E μ s p q = ∑ i : V, p i * rKv E μ s (indV i) q := by
  unfold rKv
  simp_rw [rAv_sum3 E μ _ _ p q, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun k _ => by ring

lemma rKv_sum_right (E : List (WEdge V)) (μ : V → ℝ) (s p q : V → ℝ) :
    rKv E μ s p q = ∑ j : V, q j * rKv E μ s p (indV j) := by
  rw [rKv_symm, rKv_sum_left]; exact Finset.sum_congr rfl fun j _ => by rw [rKv_symm]

lemma rKv_indV_idx (E : List (WEdge V)) (μ : V → ℝ) (k : V) (p q : V → ℝ) :
    rKv E μ (indV k) p q = rAv E μ (indV k) (indV k) p q := by
  unfold rKv indV; simp [ite_mul, one_mul, zero_mul]

lemma rBv_sum_x {k : Nat} (E : List (WEdge V)) (z : Fin k → V → ℝ)
    (x y : V → ℝ) (ξ ζ : Fin k → ℝ) :
    rBv E z x y ξ ζ = ∑ i : V, x i * rBv E z (indV i) y ξ ζ := by
  unfold rBv; dsimp only
  rw [rKv_sum_left, rAv_sum1 E _ x y, rAv_sum1 E _ x (rVec z ξ)]
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]

lemma rBv_sum_y {k : Nat} (E : List (WEdge V)) (z : Fin k → V → ℝ)
    (x y : V → ℝ) (ξ ζ : Fin k → ℝ) :
    rBv E z x y ξ ζ = ∑ j : V, y j * rBv E z x (indV j) ξ ζ := by
  unfold rBv; dsimp only
  rw [rKv_sum_right, rAv_sum2 E _ x y, rAv_sum3 E _ x (rVec z ξ) y]
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]

lemma rFv_sum_x {k : Nat} (E : List (WEdge V)) (z : Fin k → V → ℝ)
    (x y : V → ℝ) (ξ : Fin k → ℝ) :
    rFv E z x y ξ = ∑ i : V, x i * rFv E z (indV i) y ξ :=
  rBv_sum_x E z x y ξ ξ

lemma rFv_sum_y {k : Nat} (E : List (WEdge V)) (z : Fin k → V → ℝ)
    (x y : V → ℝ) (ξ : Fin k → ℝ) :
    rFv E z x y ξ = ∑ j : V, y j * rFv E z x (indV j) ξ :=
  rBv_sum_y E z x y ξ ξ

lemma rLv_sum_x {k : Nat} (E : List (WEdge V)) (z : Fin k → V → ℝ)
    (x y : V → ℝ) (ξ : Fin k → ℝ) :
    rLv E z x y ξ = ∑ i : V, x i * rLv E z (indV i) y ξ :=
  rBv_sum_x E z x y ξ (fun _ => 1)

/-- Centeno's equation `(eq:l)`: `B_{xy}(ξ, 1) = K_y(x, r(ξ))`. -/
lemma rBv_one_right {k : Nat} (E : List (WEdge V)) (hw : ∀ e ∈ E, 0 ≤ e.2.2)
    (z : Fin k → V → ℝ) (hz : ∀ i v, 0 ≤ z i v) (x y : V → ℝ) (ξ : Fin k → ℝ) :
    let μ : V → ℝ := fun v => ∑ i : Fin k, z i v
    rBv E z x y ξ (fun _ => 1) = rKv E μ y x (rVec z ξ) := by
  intro μ
  have hμ : ∀ v, 0 ≤ μ v := fun v => Finset.sum_nonneg fun i _ => hz i v
  have hr1 : rVec z (fun _ => 1) = μ := by funext v; simp [rVec, μ]
  have hξ1 : (fun i => ξ i * (1 : ℝ)) = ξ := by funext i; ring
  unfold rBv; dsimp only
  rw [hr1, hξ1]
  have h1 := rA_mu_eq E hw μ hμ x y (rVec z ξ)
  have h2 := rA_mu_eq E hw μ hμ x (rVec z ξ) y
  have h3 := r3v_symm23 E μ x y (rVec z ξ)
  linarith

/-- Centeno's equation `(eq:l)` in the left slot: `B_{xy}(1, ξ) = K_x(y, r(ξ))`. -/
lemma rBv_one_left {k : Nat} (E : List (WEdge V)) (hw : ∀ e ∈ E, 0 ≤ e.2.2)
    (z : Fin k → V → ℝ) (hz : ∀ i v, 0 ≤ z i v) (x y : V → ℝ) (ξ : Fin k → ℝ) :
    let μ : V → ℝ := fun v => ∑ i : Fin k, z i v
    rBv E z x y (fun _ => 1) ξ = rKv E μ x y (rVec z ξ) := by
  intro μ
  have hμ : ∀ v, 0 ≤ μ v := fun v => Finset.sum_nonneg fun i _ => hz i v
  have hr1 : rVec z (fun _ => 1) = μ := by funext v; simp [rVec, μ]
  have h1ξ : (fun i => (1 : ℝ) * ξ i) = ξ := by funext i; ring
  unfold rBv; dsimp only
  rw [hr1, h1ξ]
  have h1 : rAv E μ x y μ (rVec z ξ) = rAv E μ x y (rVec z ξ) μ := rAv_symm34 _ _ _ _ _ _
  have h2 : rAv E μ x μ y (rVec z ξ) = rAv E μ y (rVec z ξ) x μ := by rw [rAv_swap]
  have hA1 := rA_mu_eq E hw μ hμ x y (rVec z ξ)
  have hA2 := rA_mu_eq E hw μ hμ y (rVec z ξ) x
  have h3 : r3v E μ x y (rVec z ξ) = r3v E μ y (rVec z ξ) x := by
    rw [r3v_symm12, r3v_symm23]
  linarith

lemma rBv_bilin_add_left {k : Nat} (E : List (WEdge V)) (z : Fin k → V → ℝ)
    (x y : V → ℝ) (ξ₁ ξ₂ ζ : Fin k → ℝ) :
    rBv E z x y (fun i => ξ₁ i + ξ₂ i) ζ = rBv E z x y ξ₁ ζ + rBv E z x y ξ₂ ζ := by
  unfold rBv; dsimp only
  have h1 : rVec z (fun i => (ξ₁ i + ξ₂ i) * ζ i) =
      fun v => rVec z (fun i => ξ₁ i * ζ i) v + rVec z (fun i => ξ₂ i * ζ i) v := by
    funext v; dsimp [rVec]; simp_rw [add_mul, Finset.sum_add_distrib]
  have h2 : rVec z (fun i => ξ₁ i + ξ₂ i) = fun v => rVec z ξ₁ v + rVec z ξ₂ v := by
    funext v; dsimp [rVec]; simp_rw [add_mul, Finset.sum_add_distrib]
  rw [h1, h2, rKv_add_idx, rAv_add3, rAv_add2]; ring

lemma rBv_bilin_add_right {k : Nat} (E : List (WEdge V)) (z : Fin k → V → ℝ)
    (x y : V → ℝ) (ξ ζ₁ ζ₂ : Fin k → ℝ) :
    rBv E z x y ξ (fun i => ζ₁ i + ζ₂ i) = rBv E z x y ξ ζ₁ + rBv E z x y ξ ζ₂ := by
  unfold rBv; dsimp only
  have h1 : rVec z (fun i => ξ i * (ζ₁ i + ζ₂ i)) =
      fun v => rVec z (fun i => ξ i * ζ₁ i) v + rVec z (fun i => ξ i * ζ₂ i) v := by
    funext v; dsimp [rVec]; simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
  have h2 : rVec z (fun i => ζ₁ i + ζ₂ i) = fun v => rVec z ζ₁ v + rVec z ζ₂ v := by
    funext v; dsimp [rVec]; simp_rw [add_mul, Finset.sum_add_distrib]
  rw [h1, h2, rKv_add_idx, rAv_add4, rAv_add4]; ring

lemma rBv_bilin_smul_left {k : Nat} (E : List (WEdge V)) (z : Fin k → V → ℝ)
    (x y : V → ℝ) (c : ℝ) (ξ ζ : Fin k → ℝ) :
    rBv E z x y (fun i => c * ξ i) ζ = c * rBv E z x y ξ ζ := by
  unfold rBv; dsimp only
  have h1 : rVec z (fun i => (c * ξ i) * ζ i) = fun v => c * rVec z (fun i => ξ i * ζ i) v := by
    funext v; dsimp [rVec]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  have h2 : rVec z (fun i => c * ξ i) = fun v => c * rVec z ξ v := by
    funext v; dsimp [rVec]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2, rKv_smul_idx, rAv_smul3, rAv_smul2]; ring

lemma rBv_bilin_smul_right {k : Nat} (E : List (WEdge V)) (z : Fin k → V → ℝ)
    (x y : V → ℝ) (c : ℝ) (ξ ζ : Fin k → ℝ) :
    rBv E z x y ξ (fun i => c * ζ i) = c * rBv E z x y ξ ζ := by
  unfold rBv; dsimp only
  have h1 : rVec z (fun i => ξ i * (c * ζ i)) = fun v => c * rVec z (fun i => ξ i * ζ i) v := by
    funext v; dsimp [rVec]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  have h2 : rVec z (fun i => c * ζ i) = fun v => c * rVec z ζ v := by
    funext v; dsimp [rVec]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2, rKv_smul_idx, rAv_smul4, rAv_smul4]; ring

/-- Combining `prop:real` over a nonnegative vector `β` in the first slot (Centeno Eq. `(eq:combine)`). -/
lemma combine_first_slot {k : Nat} (E : List (WEdge V)) (hw : ∀ e ∈ E, 0 ≤ e.2.2)
    (z : Fin k → V → ℝ) (hz : ∀ i v, 0 ≤ z i v)
    (β : V → ℝ) (hβ : ∀ v, 0 ≤ β v) (y : V) (ξ : Fin k → ℝ)
    (hpt : ∀ i : V, 0 ≤ rFv E z (indV i) (indV y) ξ ∧
      (rLv E z (indV i) (indV y) ξ) ^ 2 ≤
        2 * rM E (fun v => ∑ j : Fin k, z j v) i y * rFv E z (indV i) (indV y) ξ) :
    let μ : V → ℝ := fun v => ∑ j : Fin k, z j v
    0 ≤ rFv E z β (indV y) ξ ∧
    (rLv E z β (indV y) ξ) ^ 2 ≤ 2 * rMv E μ β (indV y) * rFv E z β (indV y) ξ := by
  intro μ
  have hμ : ∀ v, 0 ≤ μ v := fun v => Finset.sum_nonneg fun i _ => hz i v
  have hF_nn : 0 ≤ rFv E z β (indV y) ξ := by
    rw [rFv_sum_x]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hβ i) (hpt i).1
  refine ⟨hF_nn, ?_⟩
  let a (i : V) : ℝ := Real.sqrt (β i * (2 * rM E μ i y))
  let b (i : V) : ℝ := Real.sqrt (β i * rFv E z (indV i) (indV y) ξ)
  have hterm (i : V) : |β i * rLv E z (indV i) (indV y) ξ| ≤ a i * b i := by
    have hM_nn : 0 ≤ rM E μ i y := rM_nonneg E hw μ hμ i y
    have hL_le : |rLv E z (indV i) (indV y) ξ| ≤ Real.sqrt (2 * rM E μ i y * rFv E z (indV i) (indV y) ξ) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hpt i).2
    calc |β i * rLv E z (indV i) (indV y) ξ|
        = β i * |rLv E z (indV i) (indV y) ξ| := by rw [abs_mul, abs_of_nonneg (hβ i)]
      _ ≤ β i * Real.sqrt (2 * rM E μ i y * rFv E z (indV i) (indV y) ξ) :=
          mul_le_mul_of_nonneg_left hL_le (hβ i)
      _ = Real.sqrt (β i ^ 2) * Real.sqrt (2 * rM E μ i y * rFv E z (indV i) (indV y) ξ) := by
          rw [Real.sqrt_sq (hβ i)]
      _ = Real.sqrt (β i ^ 2 * (2 * rM E μ i y * rFv E z (indV i) (indV y) ξ)) := by
          rw [← Real.sqrt_mul (sq_nonneg _)]
      _ = Real.sqrt ((β i * (2 * rM E μ i y)) * (β i * rFv E z (indV i) (indV y) ξ)) := by
          congr 1; ring
      _ = a i * b i := by rw [Real.sqrt_mul (mul_nonneg (hβ i) (by linarith))]
  have habs : |rLv E z β (indV y) ξ| ≤ ∑ i : V, a i * b i := by
    rw [rLv_sum_x]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hterm i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) a b
  have ha2 : ∑ i : V, a i ^ 2 = 2 * rMv E μ β (indV y) := by
    rw [rMv_sum_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hM_nn : 0 ≤ rM E μ i y := rM_nonneg E hw μ hμ i y
    rw [Real.sq_sqrt (mul_nonneg (hβ i) (by linarith)), rMv_indV_indV]; ring
  have hb2 : ∑ i : V, b i ^ 2 = rFv E z β (indV y) ξ := by
    rw [rFv_sum_x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.sq_sqrt (mul_nonneg (hβ i) (hpt i).1)]
  rw [ha2, hb2] at hcs
  calc (rLv E z β (indV y) ξ) ^ 2
      = |rLv E z β (indV y) ξ| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ i : V, a i * b i) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (rLv E z β (indV y) ξ)]) habs
    _ ≤ 2 * rMv E μ β (indV y) * rFv E z β (indV y) ξ := hcs

/-! ### Part 2: Normalized Vertex-Removal Lemmas (`lem:remove`, `lem:step`, `eq:Psi`) -/

section VertexRemovalStep

variable (E : List (WEdge V)) (hc : cleanW E) (hw : ∀ e ∈ E, 0 ≤ e.2.2)
variable (μ : V → ℝ) (hμ : ∀ v, 0 ≤ μ v) (x : V)

private abbrev V' := {v : V // v ≠ x}
private abbrev E' := remE E x
private abbrev β' := remBeta E x
private def μ' : V' x → ℝ := fun v => μ v.1 + remBeta E x v
private noncomputable def Sval : ℝ :=
  1 + μ x + rMv (remE E x) (μ' E μ x) (remBeta E x) (fun v => μ v.1)
private noncomputable def hvec : V → ℝ := fun v =>
  if hv : v = x then 1 else rMv (remE E x) (μ' E μ x) (remBeta E x) (indV ⟨v, hv⟩)
private noncomputable def Tval : ℝ := ∑ v : V, hvec E μ x v * μ v
private noncomputable def Jmat (i j : V) : ℝ :=
  Sval E μ x * (rM E μ i j -
    if hi : i = x then 0 else if hj : j = x then 0 else rM (remE E x) (μ' E μ x) ⟨i, hi⟩ ⟨j, hj⟩)
private noncomputable def Phimat (i j : V) : ℝ :=
  Jmat E μ x i j - hvec E μ x i * hvec E μ x j

include hw hμ in
private lemma hμ'_nn (v : V' x) : 0 ≤ μ' E μ x v :=
  add_nonneg (hμ v.1) (remBeta_nonneg E hw x v)

include hw hμ in
private lemma hZ_pos : 0 < forestR E μ := forestR_pos E hw μ hμ
include hw hμ in
private lemma hZ'_pos : 0 < forestR (remE E x) (μ' E μ x) :=
  forestR_pos (remE E x) (hw_remE E hw x) (μ' E μ x) (hμ'_nn E hw μ hμ x)

private lemma hvec_x : hvec E μ x x = 1 := by simp [hvec]
private lemma hvec_ne (v : V' x) : hvec E μ x v.1 = rMv (remE E x) (μ' E μ x) (remBeta E x) (indV v) := by
  simp [hvec, v.2]

include hw hμ in
private lemma hvec_nonneg (v : V) : 0 ≤ hvec E μ x v := by
  by_cases hv : v = x
  · subst hv; simp [hvec]
  · rw [hvec_ne E μ x ⟨v, hv⟩]
    unfold rMv
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (remBeta_nonneg E hw x a)
        (rM_nonneg (remE E x) (hw_remE E hw x) (μ' E μ x) (hμ'_nn E hw μ hμ x) a b))
        (by unfold indV; split_ifs <;> norm_num)

private lemma hvec_dot (p : V → ℝ) :
    ∑ v : V, hvec E μ x v * p v = p x + rMv (remE E x) (μ' E μ x) (remBeta E x) (fun v => p v.1) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), hvec_x, one_mul]
  congr 1
  rw [rMv_sum_right (remE E x) (μ' E μ x) (remBeta E x) (fun v => p v.1)]
  refine Finset.sum_bij (fun v hv => ⟨v, (Finset.mem_erase.mp hv).1⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a _ b _ h; exact congrArg Subtype.val h
  · intro u _; exact ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩
  · intro v hv; dsimp only; rw [hvec_ne E μ x ⟨v, (Finset.mem_erase.mp hv).1⟩]; ring

include hw hμ in
private lemma Tval_nonneg : 0 ≤ Tval E μ x :=
  Finset.sum_nonneg fun v _ => mul_nonneg (hvec_nonneg E hw μ hμ x v) (hμ v)

private lemma Sval_eq_one_add_T : Sval E μ x = 1 + Tval E μ x := by
  unfold Sval Tval; rw [hvec_dot]; ring

include hw hμ in
private lemma Sval_pos : 0 < Sval E μ x := by
  rw [Sval_eq_one_add_T]; linarith [Tval_nonneg E hw μ hμ x]

include hc hw hμ in
private lemma rM_remove_xx_norm : rM E μ x x = 1 / Sval E μ x := by
  have hZ := (hZ_pos E hw μ hμ).ne'
  have hZ' := (hZ'_pos E hw μ hμ x).ne'
  have hS := (Sval_pos E hw μ hμ x).ne'
  unfold rM forestN
  rw [forestNNum_remove_xx E hc μ x, forestR_remove E hc hw μ hμ x]
  change forestR (remE E x) (μ' E μ x) / (forestR (remE E x) (μ' E μ x) * Sval E μ x) = 1 / Sval E μ x
  field_simp [hZ', hS]

include hc hw hμ in
private lemma rM_remove_xv_norm (v : V' x) : rM E μ x v.1 = hvec E μ x v.1 / Sval E μ x := by
  have hZ' := (hZ'_pos E hw μ hμ x).ne'
  have hS := (Sval_pos E hw μ hμ x).ne'
  rw [hvec_ne]
  unfold rM forestN
  rw [forestNNum_remove_xv E hc μ x v, forestR_remove E hc hw μ hμ x]
  have hrhs : rMv (remE E x) (μ' E μ x) (remBeta E x) (indV v) =
      (∑ u : V' x, remBeta E x u * forestNNum (remE E x) (μ' E μ x) u v) / forestR (remE E x) (μ' E μ x) := by
    rw [rMv_sum_left]
    simp_rw [rMv_indV_indV, rM, forestN, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => by ring
  rw [hrhs]
  change (∑ u : V' x, remBeta E x u * forestNNum (remE E x) (μ' E μ x) u v) /
      (forestR (remE E x) (μ' E μ x) * Sval E μ x) = _
  field_simp [hZ', hS]

include hc hw hμ in
private lemma rM_remove_x_any (v : V) : rM E μ x v = hvec E μ x v / Sval E μ x := by
  by_cases hv : v = x
  · rcases hv.symm with rfl; rw [rM_remove_xx_norm E hc hw μ hμ x, hvec_x]
  · exact rM_remove_xv_norm E hc hw μ hμ x ⟨v, hv⟩

include hc hw hμ in
private lemma rMv_remove_x (p : V → ℝ) : rMv E μ (indV x) p = (∑ v : V, hvec E μ x v * p v) / Sval E μ x := by
  rw [rMv_sum_right]; simp_rw [rMv_indV_indV, rM_remove_x_any E hc hw μ hμ x, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => by ring

include hc hw hμ in
private lemma r22_remove_xx_norm (i j : V' x) :
    r22 E μ x x i.1 j.1 = rM (remE E x) (μ' E μ x) i j / Sval E μ x := by
  have hZ' := (hZ'_pos E hw μ hμ x).ne'
  have hS := (Sval_pos E hw μ hμ x).ne'
  unfold r22 rM forestN
  rw [r22Num_remove_xx E hc μ x i j, forestR_remove E hc hw μ hμ x]
  change forestNNum (remE E x) (μ' E μ x) i j / (forestR (remE E x) (μ' E μ x) * Sval E μ x) = _
  field_simp [hZ', hS]

include hc hw hμ in
private lemma r22_remove_x_abc_norm (a b c : V' x) :
    Sval E μ x * r22 E μ x a.1 b.1 c.1 =
      ∑ u : V' x, remBeta E x u * r22 (remE E x) (μ' E μ x) u a b c := by
  have hZ' := (hZ'_pos E hw μ hμ x).ne'
  have hS := (Sval_pos E hw μ hμ x).ne'
  unfold r22
  rw [r22Num_remove_x_abc E hc μ x a b c, forestR_remove E hc hw μ hμ x]
  change Sval E μ x * ((∑ u : V' x, remBeta E x u * r22Num (remE E x) (μ' E μ x) u a b c) /
      (forestR (remE E x) (μ' E μ x) * Sval E μ x)) = _
  simp_rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => by field_simp [hZ', hS]

include hc hw hμ in
private lemma Jmat_xx : Jmat E μ x x x = 1 := by
  have hS := (Sval_pos E hw μ hμ x).ne'
  unfold Jmat; simp only [↓reduceDIte, sub_zero, rM_remove_xx_norm E hc hw μ hμ x]
  field_simp [hS]

include hc hw hμ in
private lemma Jmat_xv (v : V) : Jmat E μ x x v = hvec E μ x v := by
  have hS := (Sval_pos E hw μ hμ x).ne'
  unfold Jmat; simp only [↓reduceDIte, sub_zero, rM_remove_x_any E hc hw μ hμ x v]
  field_simp [hS]

private lemma Jmat_symm (i j : V) : Jmat E μ x i j = Jmat E μ x j i := by
  unfold Jmat; rw [rM_symm E μ i j]
  by_cases hi : i = x <;> by_cases hj : j = x <;> simp [hi, hj, rM_symm]

include hc hw hμ in
private lemma Jmat_vx (v : V) : Jmat E μ x v x = hvec E μ x v := by
  rw [Jmat_symm, Jmat_xv E hc hw μ hμ x v]

include hc hw hμ in
/-- `J = S² K_x` entrywise (`lem:remove`, first part of `eq:J`)! -/
private lemma Jmat_eq_S2_rAv_xx (i j : V) :
    Jmat E μ x i j = (Sval E μ x) ^ 2 * rAv E μ (indV x) (indV x) (indV i) (indV j) := by
  have hS := (Sval_pos E hw μ hμ x).ne'
  unfold rAv; rw [rMv_indV_indV, rMv_indV_indV, r22v_indV, rM_remove_xx_norm E hc hw μ hμ x]
  by_cases hi : i = x
  · rcases hi.symm with rfl; rw [r22_self_zero, sub_zero, Jmat_xv E hc hw μ hμ x j, rM_remove_x_any E hc hw μ hμ x j]
    field_simp [hS]
  · by_cases hj : j = x
    · rcases hj.symm with rfl
      have h0 : r22 E μ x x i x = 0 := by rw [r22_symm34]; exact r22_self_zero E μ x x i
      rw [h0, sub_zero, Jmat_vx E hc hw μ hμ x i, rM_symm E μ i x, rM_remove_x_any E hc hw μ hμ x i]
      field_simp [hS]
    · rw [r22_remove_xx_norm E hc hw μ hμ x ⟨i, hi⟩ ⟨j, hj⟩]
      unfold Jmat; simp only [hi, hj, ↓reduceDIte]; field_simp [hS]

include hc hw hμ in
private lemma Jmat_quad_eq_S2_Kx (p q : V → ℝ) :
    ∑ i : V, ∑ j : V, p i * q j * Jmat E μ x i j =
      (Sval E μ x) ^ 2 * rKv E μ (indV x) p q := by
  rw [rKv_indV_idx, rAv_sum3]
  simp_rw [rAv_sum4 E μ (indV x) (indV x) _ q, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Jmat_eq_S2_rAv_xx E hc hw μ hμ x i j]; ring

include hc hw hμ in
private lemma Jmat_diag_nonneg (v : V) : 0 ≤ Jmat E μ x v v := by
  have h := Jmat_quad_eq_S2_Kx E hc hw μ hμ x (indV v) (indV v)
  have hL : ∑ i : V, ∑ j : V, indV v i * indV v j * Jmat E μ x i j = Jmat E μ x v v := by
    simp [indV, ite_mul, one_mul, zero_mul]
  rw [hL] at h; rw [h]
  exact mul_nonneg (sq_nonneg _)
    (rKv_psd E hc hw μ hμ (indV x) (fun u => by unfold indV; split_ifs <;> norm_num) (indV v))

include hc hw hμ in
/-- Schur-complement PSD of `Φ = J - h hᵀ` directly from `rKv_psd`! -/
private lemma Phimat_psd (p : V → ℝ) :
    0 ≤ ∑ i : V, ∑ j : V, p i * p j * Phimat E μ x i j := by
  let c : ℝ := -(∑ i : V, if i = x then 0 else p i * hvec E μ x i)
  let w : V → ℝ := fun v => if v = x then c else p v
  have hpsd := rKv_psd E hc hw μ hμ (indV x) (fun u => by unfold indV; split_ifs <;> norm_num) w
  have hJ := Jmat_quad_eq_S2_Kx E hc hw μ hμ x w w
  have h0 : 0 ≤ ∑ i : V, ∑ j : V, w i * w j * Jmat E μ x i j := by
    rw [hJ]; exact mul_nonneg (sq_nonneg _) hpsd
  have hhw : ∑ i : V, w i * hvec E μ x i = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have h1 : w x * hvec E μ x x = c := by simp [w, hvec_x]
    have h2 : ∑ i ∈ Finset.univ.erase x, w i * hvec E μ x i =
        ∑ i : V, if i = x then 0 else p i * hvec E μ x i := by
      symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
      simp only [↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun i hi => by simp [w, (Finset.mem_erase.mp hi).1]
    rw [h1, h2]; dsimp [c]; ring
  have hPhi_x (j : V) : Phimat E μ x x j = 0 := by
    unfold Phimat; rw [Jmat_xv E hc hw μ hμ x j, hvec_x, one_mul, sub_self]
  have hPhi_jx (i : V) : Phimat E μ x i x = 0 := by
    unfold Phimat; rw [Jmat_vx E hc hw μ hμ x i, hvec_x, mul_one, sub_self]
  have hdecomp : ∑ i : V, ∑ j : V, w i * w j * Jmat E μ x i j =
      ∑ i : V, ∑ j : V, p i * p j * Phimat E μ x i j := by
    have h1 : ∑ i : V, ∑ j : V, w i * w j * Jmat E μ x i j =
        (∑ i : V, w i * hvec E μ x i) ^ 2 + ∑ i : V, ∑ j : V, w i * w j * Phimat E μ x i j := by
      have hsq : (∑ i : V, w i * hvec E μ x i) ^ 2 =
          ∑ i : V, ∑ j : V, w i * w j * (hvec E μ x i * hvec E μ x j) := by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsq]; simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        unfold Phimat; ring
    rw [h1, hhw, sq, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : i = x
    · subst hi; simp [hPhi_x]
    · by_cases hj : j = x
      · subst hj; simp [hPhi_jx]
      · simp [w, hi, hj]
  rw [← hdecomp]; exact h0

include hc hw hμ in
/-- Centeno's `eq:J` third identity: `J μ + diag J = S h`! -/
private lemma Jmat_row_sum (i : V) :
    (∑ j : V, Jmat E μ x i j * μ j) + Jmat E μ x i i = Sval E μ x * hvec E μ x i := by
  by_cases hi : i = x
  · rcases hi.symm with rfl
    rw [Jmat_xx E hc hw μ hμ x, hvec_x, mul_one, Sval_eq_one_add_T]
    have h1 : ∑ j : V, Jmat E μ x x j * μ j = Tval E μ x :=
      Finset.sum_congr rfl fun j _ => by rw [Jmat_xv E hc hw μ hμ x j]
    rw [h1]; ring
  · let i' : V' x := ⟨i, hi⟩
    have hrowE := rM_row_sum E hw μ hμ i
    have hrowE' := rM_row_sum (remE E x) (hw_remE E hw x) (μ' E μ x) (hμ'_nn E hw μ hμ x) i'
    have hsumE : ∑ j : V, μ j * rM E μ i j =
        μ x * (hvec E μ x i / Sval E μ x) + ∑ j' : V' x, μ j'.1 * rM E μ i j'.1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), rM_symm E μ i x,
          rM_remove_x_any E hc hw μ hμ x i]
      congr 1
      refine Finset.sum_bij (fun v hv => ⟨v, (Finset.mem_erase.mp hv).1⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun u _ => ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
        (fun _ _ => rfl)
    have hsumE' : ∑ j' : V' x, μ' E μ x j' * rM (remE E x) (μ' E μ x) i' j' =
        (∑ j' : V' x, μ j'.1 * rM (remE E x) (μ' E μ x) i' j') + hvec E μ x i := by
      have hh : hvec E μ x i = ∑ j' : V' x, remBeta E x j' * rM (remE E x) (μ' E μ x) i' j' := by
        rw [hvec_ne E μ x i', rMv_sum_left]
        refine Finset.sum_congr rfl fun j' _ => by rw [rMv_indV_indV, rM_symm]
      rw [hh, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j' _ => by dsimp [μ']; ring
    have hJsum : ∑ j : V, Jmat E μ x i j * μ j =
        hvec E μ x i * μ x +
        Sval E μ x * (∑ j' : V' x, μ j'.1 * rM E μ i j'.1 -
          ∑ j' : V' x, μ j'.1 * rM (remE E x) (μ' E μ x) i' j') := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), Jmat_vx E hc hw μ hμ x i]
      congr 1
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_bij (fun v hv => ⟨v, (Finset.mem_erase.mp hv).1⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun u _ => ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
        (fun v hv => ?_)
      have hvx : v ≠ x := (Finset.mem_erase.mp hv).1
      unfold Jmat; simp only [hi, hvx, ↓reduceDIte]; ring
    have hJii : Jmat E μ x i i = Sval E μ x * (rM E μ i i - rM (remE E x) (μ' E μ x) i' i') := by
      unfold Jmat; simp only [hi, ↓reduceDIte]; rfl
    have hS := (Sval_pos E hw μ hμ x).ne'
    rw [hJsum, hJii]
    have hrowE_comm : ∑ j : V, μ j * rM E μ i j + rM E μ i i = 1 := by
      simpa [mul_comm] using hrowE
    have hrowE'_comm : ∑ j' : V' x, μ' E μ x j' * rM (remE E x) (μ' E μ x) i' j' +
        rM (remE E x) (μ' E μ x) i' i' = 1 := by
      simpa [mul_comm] using hrowE'
    have hsub : (rM E μ i i - rM (remE E x) (μ' E μ x) i' i') +
        (∑ j' : V' x, μ j'.1 * rM E μ i j'.1 - ∑ j' : V' x, μ j'.1 * rM (remE E x) (μ' E μ x) i' j') =
        hvec E μ x i - μ x * (hvec E μ x i / Sval E μ x) := by
      linarith [hrowE_comm, hrowE'_comm, hsumE, hsumE']
    calc hvec E μ x i * μ x +
          Sval E μ x * (∑ j' : V' x, μ j'.1 * rM E μ i j'.1 -
            ∑ j' : V' x, μ j'.1 * rM (remE E x) (μ' E μ x) i' j') +
          Sval E μ x * (rM E μ i i - rM (remE E x) (μ' E μ x) i' i')
        = hvec E μ x i * μ x + Sval E μ x *
            ((rM E μ i i - rM (remE E x) (μ' E μ x) i' i') +
             (∑ j' : V' x, μ j'.1 * rM E μ i j'.1 - ∑ j' : V' x, μ j'.1 * rM (remE E x) (μ' E μ x) i' j')) := by ring
      _ = hvec E μ x i * μ x + Sval E μ x * (hvec E μ x i - μ x * (hvec E μ x i / Sval E μ x)) := by rw [hsub]
      _ = Sval E μ x * hvec E μ x i := by field_simp [hS]; ring

include hc hw hμ in
/-- Centeno's `eq:Phi`: `Φ_{ij} = K'_β(i, j) + A'(i j | β β) - A'(i β | j β)` for `i, j ∈ V'`! -/
private lemma Phimat_eq_formula (i j : V' x) :
    Phimat E μ x i.1 j.1 =
      rKv (remE E x) (μ' E μ x) (remBeta E x) (indV i) (indV j) +
      rAv (remE E x) (μ' E μ x) (indV i) (indV j) (remBeta E x) (remBeta E x) -
      rAv (remE E x) (μ' E μ x) (indV i) (remBeta E x) (indV j) (remBeta E x) := by
  have hZ' := (hZ'_pos E hw μ hμ x).ne'
  have hS_row : 1 + μ x + ∑ k : V' x, remBeta E x k =
      Sval E μ x + (∑ k : V' x, remBeta E x k * rM (remE E x) (μ' E μ x) k k) +
        rMv (remE E x) (μ' E μ x) (remBeta E x) (remBeta E x) := by
    have hsum_b : ∑ k : V' x, remBeta E x k =
        (∑ k : V' x, remBeta E x k * rM (remE E x) (μ' E μ x) k k) +
        rMv (remE E x) (μ' E μ x) (remBeta E x) (fun v => μ v.1) +
        rMv (remE E x) (μ' E μ x) (remBeta E x) (remBeta E x) := by
      have h1 : ∀ k : V' x, remBeta E x k =
          remBeta E x k * rM (remE E x) (μ' E μ x) k k +
          ∑ l : V' x, remBeta E x k * μ l.1 * rM (remE E x) (μ' E μ x) k l +
          ∑ l : V' x, remBeta E x k * remBeta E x l * rM (remE E x) (μ' E μ x) k l := by
        intro k
        have hr := rM_row_sum (remE E x) (hw_remE E hw x) (μ' E μ x) (hμ'_nn E hw μ hμ x) k
        have hmul := congrArg (remBeta E x k * ·) hr
        simp only [mul_one, mul_add, Finset.mul_sum] at hmul
        calc remBeta E x k
            = (∑ l : V' x, remBeta E x k * (rM (remE E x) (μ' E μ x) k l * μ' E μ x l)) +
              remBeta E x k * rM (remE E x) (μ' E μ x) k k := hmul.symm
          _ = remBeta E x k * rM (remE E x) (μ' E μ x) k k +
              ∑ l : V' x, (remBeta E x k * μ l.1 * rM (remE E x) (μ' E μ x) k l +
                remBeta E x k * remBeta E x l * rM (remE E x) (μ' E μ x) k l) := by
              rw [add_comm]; congr 1
              exact Finset.sum_congr rfl fun l _ => by dsimp [μ']; ring
          _ = remBeta E x k * rM (remE E x) (μ' E μ x) k k +
              ∑ l : V' x, remBeta E x k * μ l.1 * rM (remE E x) (μ' E μ x) k l +
              ∑ l : V' x, remBeta E x k * remBeta E x l * rM (remE E x) (μ' E μ x) k l := by
              rw [Finset.sum_add_distrib, add_assoc]
      calc ∑ k : V' x, remBeta E x k
          = ∑ k : V' x, (remBeta E x k * rM (remE E x) (μ' E μ x) k k +
              ∑ l : V' x, remBeta E x k * μ l.1 * rM (remE E x) (μ' E μ x) k l +
              ∑ l : V' x, remBeta E x k * remBeta E x l * rM (remE E x) (μ' E μ x) k l) :=
            Finset.sum_congr rfl fun k _ => h1 k
        _ = _ := by
            simp_rw [Finset.sum_add_distrib]; unfold rMv
            congr 1
            · congr 1
              exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
            · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    unfold Sval; linarith
  have hSM : Sval E μ x * rM E μ i.1 j.1 =
      (1 + μ x + ∑ k : V' x, remBeta E x k) * rM (remE E x) (μ' E μ x) i j -
      (∑ k : V' x, remBeta E x k * r22 (remE E x) (μ' E μ x) k k i j) -
      r22v (remE E x) (μ' E μ x) (remBeta E x) (remBeta E x) (indV i) (indV j) +
      r22v (remE E x) (μ' E μ x) (remBeta E x) (indV i) (remBeta E x) (indV j) := by
    have hcount := forestNNum_remove_ij E hc μ x i j
    have hZ := forestR_remove E hc hw μ hμ x
    have hS := (Sval_pos E hw μ hμ x).ne'
    have hdiv := congrArg (· / forestR (remE E x) (μ' E μ x)) hcount
    have hL : forestNNum E μ i.1 j.1 / forestR (remE E x) (μ' E μ x) = Sval E μ x * rM E μ i.1 j.1 := by
      unfold rM forestN; rw [hZ]
      change forestNNum E μ i.1 j.1 / forestR (remE E x) (μ' E μ x) =
        Sval E μ x * (forestNNum E μ i.1 j.1 / (forestR (remE E x) (μ' E μ x) * Sval E μ x))
      field_simp [hZ', hS]
    rw [hL] at hdiv; rw [hdiv]
    have h22_bb : r22v (remE E x) (μ' E μ x) (remBeta E x) (remBeta E x) (indV i) (indV j) =
        (∑ k : V' x, ∑ l : V' x, remBeta E x k * remBeta E x l * r22Num (remE E x) (μ' E μ x) k l i j) /
          forestR (remE E x) (μ' E μ x) := by
      rw [r22v_eq_nested]
      simp_rw [sum_indV_mul, r22, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have h22_bi : r22v (remE E x) (μ' E μ x) (remBeta E x) (indV i) (remBeta E x) (indV j) =
        (∑ k : V' x, ∑ l : V' x, remBeta E x k * remBeta E x l * r22Num (remE E x) (μ' E μ x) k i l j) /
          forestR (remE E x) (μ' E μ x) := by
      rw [r22v_eq_nested]
      simp_rw [sum_indV_mul, r22, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have h22_kk : (∑ k : V' x, remBeta E x k * r22 (remE E x) (μ' E μ x) k k i j) =
        (∑ k : V' x, remBeta E x k * r22Num (remE E x) (μ' E μ x) k k i j) /
          forestR (remE E x) (μ' E μ x) := by
      unfold r22; simp_rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h22_bb, h22_bi, h22_kk]; unfold rM forestN μ'; ring
  have hK : rKv (remE E x) (μ' E μ x) (remBeta E x) (indV i) (indV j) =
      (∑ k : V' x, remBeta E x k * rM (remE E x) (μ' E μ x) k k) * rM (remE E x) (μ' E μ x) i j -
      (∑ k : V' x, remBeta E x k * r22 (remE E x) (μ' E μ x) k k i j) := by
    unfold rKv rAv
    have hterm : ∀ k : V' x,
        remBeta E x k * (rMv (remE E x) (μ' E μ x) (fun v => if v = k then 1 else 0) (fun v => if v = k then 1 else 0) *
          rMv (remE E x) (μ' E μ x) (indV i) (indV j) -
          r22v (remE E x) (μ' E μ x) (fun v => if v = k then 1 else 0) (fun v => if v = k then 1 else 0) (indV i) (indV j)) =
        remBeta E x k * rM (remE E x) (μ' E μ x) k k * rM (remE E x) (μ' E μ x) i j -
          remBeta E x k * r22 (remE E x) (μ' E μ x) k k i j := by
      intro k
      change remBeta E x k * (rMv (remE E x) (μ' E μ x) (indV k) (indV k) *
        rMv (remE E x) (μ' E μ x) (indV i) (indV j) -
        r22v (remE E x) (μ' E μ x) (indV k) (indV k) (indV i) (indV j)) = _
      rw [rMv_indV_indV, rMv_indV_indV, r22v_indV]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_mul]
  have hA1 : rAv (remE E x) (μ' E μ x) (indV i) (indV j) (remBeta E x) (remBeta E x) =
      rMv (remE E x) (μ' E μ x) (remBeta E x) (remBeta E x) * rM (remE E x) (μ' E μ x) i j -
      r22v (remE E x) (μ' E μ x) (remBeta E x) (remBeta E x) (indV i) (indV j) := by
    rw [rAv_swap]; unfold rAv; rw [rMv_indV_indV]
  have hA2 : rAv (remE E x) (μ' E μ x) (indV i) (remBeta E x) (indV j) (remBeta E x) =
      hvec E μ x i.1 * hvec E μ x j.1 -
      r22v (remE E x) (μ' E μ x) (remBeta E x) (indV i) (remBeta E x) (indV j) := by
    rw [rAv_symm12, rAv_symm34]; unfold rAv; rw [hvec_ne, hvec_ne]
  have hJij : Jmat E μ x i.1 j.1 = Sval E μ x * rM E μ i.1 j.1 - Sval E μ x * rM (remE E x) (μ' E μ x) i j := by
    unfold Jmat; simp only [i.2, j.2, ↓reduceDIte]; ring
  unfold Phimat; rw [hJij, hSM, hS_row, hK, hA1, hA2]; ring

/-- Centeno's `Psi(ξ, ζ) = ∑_v J_{vv} r(ξ ζ)_v + Φ(r(ξ), r(ζ))` and `eq:Psi`: `Ψ(ξ, ξ) ≥ T g²`! -/
private noncomputable def Psiform {k : Nat} (z : Fin k → V → ℝ) (ξ ζ : Fin k → ℝ) : ℝ :=
  (∑ v : V, Jmat E μ x v v * rVec z (fun i => ξ i * ζ i) v) +
  ∑ i : V, ∑ j : V, rVec z ξ i * rVec z ζ j * Phimat E μ x i j

include hc hw hμ in
private lemma Psiform_nonneg {k : Nat} (z : Fin k → V → ℝ) (hz : ∀ i v, 0 ≤ z i v) (ξ : Fin k → ℝ) :
    0 ≤ Psiform E μ x z ξ ξ := by
  unfold Psiform
  refine add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (Jmat_diag_nonneg E hc hw μ hμ x v) ?_)
    (Phimat_psd E hc hw μ hμ x (rVec z ξ))
  exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_self_nonneg _) (hz i v)

include hc hw hμ in
private lemma Psiform_one_right {k : Nat} (z : Fin k → V → ℝ) (hμ_eq : μ = fun v => ∑ i : Fin k, z i v)
    (ξ : Fin k → ℝ) :
    Psiform E μ x z ξ (fun _ => 1) = ∑ v : V, hvec E μ x v * rVec z ξ v := by
  have hr1 : rVec z (fun _ => 1) = μ := by funext v; rw [hμ_eq]; simp [rVec]
  have hξ1 : (fun i => ξ i * (1 : ℝ)) = ξ := by funext i; ring
  unfold Psiform; rw [hr1, hξ1]
  have hPhi : ∑ i : V, ∑ j : V, rVec z ξ i * μ j * Phimat E μ x i j =
      (∑ i : V, rVec z ξ i * ∑ j : V, Jmat E μ x i j * μ j) -
      (∑ i : V, hvec E μ x i * rVec z ξ i) * Tval E μ x := by
    have hT : (∑ i : V, hvec E μ x i * rVec z ξ i) * Tval E μ x =
        ∑ i : V, ∑ j : V, rVec z ξ i * μ j * (hvec E μ x i * hvec E μ x j) := by
      unfold Tval; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hT]; simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      unfold Phimat; ring
  rw [hPhi]
  have hcomb : (∑ v : V, Jmat E μ x v v * rVec z ξ v) +
      (∑ i : V, rVec z ξ i * ∑ j : V, Jmat E μ x i j * μ j) =
      Sval E μ x * ∑ i : V, hvec E μ x i * rVec z ξ i := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hrow := Jmat_row_sum E hc hw μ hμ x i
    linear_combination rVec z ξ i * hrow
  rw [Sval_eq_one_add_T] at hcomb; linarith

include hc hw hμ in
private lemma Psiform_one_one {k : Nat} (z : Fin k → V → ℝ) (hμ_eq : μ = fun v => ∑ i : Fin k, z i v) :
    Psiform E μ x z (fun _ => 1) (fun _ => 1) = Tval E μ x := by
  rw [Psiform_one_right E hc hw μ hμ x z hμ_eq]
  have hr1 : rVec z (fun _ => 1) = μ := by funext v; rw [hμ_eq]; simp [rVec]
  rw [hr1]; rfl

private lemma Psiform_sub_one {k : Nat} (z : Fin k → V → ℝ) (ξ : Fin k → ℝ) (g : ℝ) :
    Psiform E μ x z (fun i => ξ i - g) (fun i => ξ i - g) =
      Psiform E μ x z ξ ξ - 2 * g * Psiform E μ x z ξ (fun _ => 1) +
      g ^ 2 * Psiform E μ x z (fun _ => 1) (fun _ => 1) := by
  unfold Psiform
  have h1 (v : V) : rVec z (fun i => (ξ i - g) * (ξ i - g)) v =
      rVec z (fun i => ξ i * ξ i) v - 2 * g * rVec z (fun i => ξ i * 1) v +
      g ^ 2 * rVec z (fun _ => (1 : ℝ) * 1) v := by
    unfold rVec; simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have h2 (v : V) : rVec z (fun i => ξ i - g) v = rVec z ξ v - g * rVec z (fun _ => 1) v := by
    unfold rVec; simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hPhi_symm (i j : V) : Phimat E μ x i j = Phimat E μ x j i := by
    unfold Phimat; rw [Jmat_symm E μ x i j]; ring
  have hcross : ∑ i : V, ∑ j : V, rVec z (fun _ => 1) i * rVec z ξ j * Phimat E μ x i j =
      ∑ i : V, ∑ j : V, rVec z ξ i * rVec z (fun _ => 1) j * Phimat E μ x i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hPhi_symm j i]; ring
  have hA : ∑ v : V, Jmat E μ x v v * rVec z (fun i => (ξ i - g) * (ξ i - g)) v =
      (∑ v : V, Jmat E μ x v v * rVec z (fun i => ξ i * ξ i) v) -
      2 * g * (∑ v : V, Jmat E μ x v v * rVec z (fun i => ξ i * 1) v) +
      g ^ 2 * (∑ v : V, Jmat E μ x v v * rVec z (fun _ => (1 : ℝ) * 1) v) := by
    simp_rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  have hB : ∑ i : V, ∑ j : V, rVec z (fun i => ξ i - g) i * rVec z (fun i => ξ i - g) j * Phimat E μ x i j =
      (∑ i : V, ∑ j : V, rVec z ξ i * rVec z ξ j * Phimat E μ x i j) -
      2 * g * (∑ i : V, ∑ j : V, rVec z ξ i * rVec z (fun _ => 1) j * Phimat E μ x i j) +
      g ^ 2 * (∑ i : V, ∑ j : V, rVec z (fun _ => 1) i * rVec z (fun _ => 1) j * Phimat E μ x i j) := by
    have hsplit : ∑ i : V, ∑ j : V, (rVec z ξ i - g * rVec z (fun _ => 1) i) *
          (rVec z ξ j - g * rVec z (fun _ => 1) j) * Phimat E μ x i j =
        (∑ i : V, ∑ j : V, rVec z ξ i * rVec z ξ j * Phimat E μ x i j) -
        g * (∑ i : V, ∑ j : V, rVec z ξ i * rVec z (fun _ => 1) j * Phimat E μ x i j) -
        g * (∑ i : V, ∑ j : V, rVec z (fun _ => 1) i * rVec z ξ j * Phimat E μ x i j) +
        g ^ 2 * (∑ i : V, ∑ j : V, rVec z (fun _ => 1) i * rVec z (fun _ => 1) j * Phimat E μ x i j) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h2]; rw [hsplit, hcross]; ring
  rw [hA, hB]; ring

include hc hw hμ in
/-- Centeno's Equation `(eq:Psi)`: there exists `g : ℝ` with `h(r(ξ)) = g * T` and `Ψ(ξ, ξ) ≥ T * g²`! -/
private lemma exists_g_Psiform {k : Nat} (z : Fin k → V → ℝ) (hz : ∀ i v, 0 ≤ z i v)
    (hμ_eq : μ = fun v => ∑ i : Fin k, z i v) (ξ : Fin k → ℝ) :
    ∃ g : ℝ, (∑ v : V, hvec E μ x v * rVec z ξ v) = g * Tval E μ x ∧
      Tval E μ x * g ^ 2 ≤ Psiform E μ x z ξ ξ := by
  by_cases hT : Tval E μ x = 0
  · refine ⟨0, ?_, ?_⟩
    · rw [hT, mul_zero]
      have hterm0 (v : V) (i : Fin k) : hvec E μ x v * z i v = 0 := by
        have hv0 : hvec E μ x v * μ v = 0 := by
          have hnn : ∀ w ∈ (Finset.univ : Finset V), 0 ≤ hvec E μ x w * μ w :=
            fun w _ => mul_nonneg (hvec_nonneg E hw μ hμ x w) (hμ w)
          exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hT v (Finset.mem_univ v)
        have hsum : ∑ j : Fin k, hvec E μ x v * z j v = 0 := by
          rw [← Finset.mul_sum]; simpa [hμ_eq] using hv0
        exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          mul_nonneg (hvec_nonneg E hw μ hμ x v) (hz j v)).mp hsum i (Finset.mem_univ i)
      refine Finset.sum_eq_zero fun v _ => ?_
      unfold rVec; rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun i _ => by
        calc hvec E μ x v * (ξ i * z i v) = ξ i * (hvec E μ x v * z i v) := by ring
          _ = 0 := by rw [hterm0 v i, mul_zero]
    · rw [hT, zero_mul]; exact Psiform_nonneg E hc hw μ hμ x z hz ξ
  · let hr := ∑ v : V, hvec E μ x v * rVec z ξ v
    let g := hr / Tval E μ x
    refine ⟨g, by dsimp [g, hr]; field_simp [hT], ?_⟩
    have hnn := Psiform_nonneg E hc hw μ hμ x z hz (fun i => ξ i - g)
    rw [Psiform_sub_one, Psiform_one_right E hc hw μ hμ x z hμ_eq,
        Psiform_one_one E hc hw μ hμ x z hμ_eq] at hnn
    have hgT : hr = g * Tval E μ x := by dsimp [g]; field_simp [hT]
    change 0 ≤ Psiform E μ x z ξ ξ - 2 * g * hr + g ^ 2 * Tval E μ x at hnn
    rw [hgT] at hnn; linarith

include hc hw hμ in
/-- Base & diagonal case `x = y` of `prop:real` (no IH needed!). -/
private lemma prop_real_diag {k : Nat} (z : Fin k → V → ℝ) (hz : ∀ i v, 0 ≤ z i v)
    (hμ_eq : μ = fun v => ∑ i : Fin k, z i v) (ξ : Fin k → ℝ) :
    0 ≤ rFv E z (indV x) (indV x) ξ ∧
    (rLv E z (indV x) (indV x) ξ) ^ 2 ≤ 2 * rM E μ x x * rFv E z (indV x) (indV x) ξ := by
  have hS_pos := Sval_pos E hw μ hμ x
  have hS_ne := hS_pos.ne'
  have hF_eq : (Sval E μ x) ^ 2 * rFv E z (indV x) (indV x) ξ = Psiform E μ x z ξ ξ := by
    unfold rFv rBv Psiform; dsimp only; rw [← hμ_eq]
    have hK_eq : (Sval E μ x) ^ 2 * rKv E μ (rVec z (fun i => ξ i * ξ i)) (indV x) (indV x) =
        ∑ v : V, Jmat E μ x v v * rVec z (fun i => ξ i * ξ i) v := by
      unfold rKv; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
      have hswap : rAv E μ (indV v) (indV v) (indV x) (indV x) = rAv E μ (indV x) (indV x) (indV v) (indV v) :=
        rAv_swap _ _ _ _ _ _
      change (Sval E μ x) ^ 2 * (rVec z (fun i => ξ i * ξ i) v * rAv E μ (indV v) (indV v) (indV x) (indV x)) = _
      rw [hswap, Jmat_eq_S2_rAv_xx E hc hw μ hμ x v v]; ring
    have hA1 : (Sval E μ x) ^ 2 * rAv E μ (indV x) (indV x) (rVec z ξ) (rVec z ξ) =
        ∑ i : V, ∑ j : V, rVec z ξ i * rVec z ξ j * Jmat E μ x i j := by
      rw [Jmat_quad_eq_S2_Kx E hc hw μ hμ x (rVec z ξ) (rVec z ξ), rKv_indV_idx]
    have hA2 : (Sval E μ x) ^ 2 * rAv E μ (indV x) (rVec z ξ) (indV x) (rVec z ξ) =
        (∑ v : V, hvec E μ x v * rVec z ξ v) ^ 2 := by
      unfold rAv
      have h22z : r22v E μ (indV x) (rVec z ξ) (indV x) (rVec z ξ) = 0 := by
        rw [r22v_eq_nested, sum_indV_mul]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [sum_indV_mul]
        have h0 : ∑ l : V, rVec z ξ l * r22 E μ x j x l = 0 :=
          Finset.sum_eq_zero fun l _ => by rw [r22_self_zero, mul_zero]
        rw [h0, mul_zero]
      rw [h22z, sub_zero, rMv_remove_x E hc hw μ hμ x]; field_simp [hS_ne]
    have hPhi : ∑ i : V, ∑ j : V, rVec z ξ i * rVec z ξ j * Phimat E μ x i j =
        (∑ i : V, ∑ j : V, rVec z ξ i * rVec z ξ j * Jmat E μ x i j) -
        (∑ v : V, hvec E μ x v * rVec z ξ v) ^ 2 := by
      have hsq : (∑ v : V, hvec E μ x v * rVec z ξ v) ^ 2 =
          ∑ i : V, ∑ j : V, rVec z ξ i * rVec z ξ j * (hvec E μ x i * hvec E μ x j) := by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsq]; simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by unfold Phimat; ring
    have hlin : (Sval E μ x) ^ 2 *
          (rKv E μ (rVec z (fun i => ξ i * ξ i)) (indV x) (indV x) +
           rAv E μ (indV x) (indV x) (rVec z ξ) (rVec z ξ) -
           rAv E μ (indV x) (rVec z ξ) (indV x) (rVec z ξ)) =
        (Sval E μ x) ^ 2 * rKv E μ (rVec z (fun i => ξ i * ξ i)) (indV x) (indV x) +
        (Sval E μ x) ^ 2 * rAv E μ (indV x) (indV x) (rVec z ξ) (rVec z ξ) -
        (Sval E μ x) ^ 2 * rAv E μ (indV x) (rVec z ξ) (indV x) (rVec z ξ) := by ring
    rw [hlin, hK_eq, hA1, hA2, hPhi]; ring
  have hL_eq : (Sval E μ x) ^ 2 * rLv E z (indV x) (indV x) ξ = ∑ v : V, hvec E μ x v * rVec z ξ v := by
    unfold rLv; rw [rBv_one_right E hw z hz (indV x) (indV x) ξ]; rw [← hμ_eq]
    rw [← Jmat_quad_eq_S2_Kx E hc hw μ hμ x (indV x) (rVec z ξ)]
    have hcollapse : ∑ i : V, ∑ j : V, indV x i * rVec z ξ j * Jmat E μ x i j =
        ∑ v : V, rVec z ξ v * Jmat E μ x x v := by
      have h1 : ∀ i : V, ∑ j : V, indV x i * rVec z ξ j * Jmat E μ x i j =
          indV x i * ∑ j : V, rVec z ξ j * Jmat E μ x i j := fun i => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [h1]; exact sum_indV_mul x _
    rw [hcollapse]
    refine Finset.sum_congr rfl fun v _ => by rw [Jmat_xv E hc hw μ hμ x v]; ring
  obtain ⟨g, hhr, hPsi⟩ := exists_g_Psiform E hc hw μ hμ x z hz hμ_eq ξ
  have hT_nn := Tval_nonneg E hw μ hμ x
  have hT_le_S : Tval E μ x ≤ Sval E μ x := by rw [Sval_eq_one_add_T]; linarith
  have hF_nn : 0 ≤ rFv E z (indV x) (indV x) ξ := by
    have h1 : 0 ≤ (Sval E μ x) ^ 2 * rFv E z (indV x) (indV x) ξ :=
      hF_eq ▸ le_trans (mul_nonneg hT_nn (sq_nonneg g)) hPsi
    exact nonneg_of_mul_nonneg_right h1 (sq_pos_of_pos hS_pos)
  refine ⟨hF_nn, ?_⟩
  rw [rM_remove_xx_norm E hc hw μ hμ x]
  have hS4 : 0 < (Sval E μ x) ^ 4 := pow_pos hS_pos 4
  have hmul : (Sval E μ x) ^ 4 * (rLv E z (indV x) (indV x) ξ) ^ 2 ≤
      (Sval E μ x) ^ 4 * (2 * (1 / Sval E μ x) * rFv E z (indV x) (indV x) ξ) := by
    have hLHS : (Sval E μ x) ^ 4 * (rLv E z (indV x) (indV x) ξ) ^ 2 = (g * Tval E μ x) ^ 2 := by
      calc (Sval E μ x) ^ 4 * (rLv E z (indV x) (indV x) ξ) ^ 2
          = ((Sval E μ x) ^ 2 * rLv E z (indV x) (indV x) ξ) ^ 2 := by ring
        _ = (g * Tval E μ x) ^ 2 := by rw [hL_eq, hhr]
    have hRHS : (Sval E μ x) ^ 4 * (2 * (1 / Sval E μ x) * rFv E z (indV x) (indV x) ξ) =
        2 * Sval E μ x * Psiform E μ x z ξ ξ := by
      rw [← hF_eq]; field_simp [hS_ne]
    rw [hLHS, hRHS]
    calc (g * Tval E μ x) ^ 2 = Tval E μ x * (Tval E μ x * g ^ 2) := by ring
      _ ≤ 2 * Sval E μ x * (Tval E μ x * g ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hT_nn (sq_nonneg g))
      _ ≤ 2 * Sval E μ x * Psiform E μ x z ξ ξ :=
          mul_le_mul_of_nonneg_left hPsi (by linarith)
  exact le_of_mul_le_mul_left hmul hS4

/-! ### Off-Diagonal Step `x ≠ y` (`lem:step`) -/

private def zExt {k : Nat} (z : Fin k → V → ℝ) : Fin (k + 1) → V' x → ℝ :=
  fun j v => if hj : j.1 < k then z ⟨j.1, hj⟩ v.1 else remBeta E x v

private def ext0 {k : Nat} (η : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  fun j => if hj : j.1 < k then η ⟨j.1, hj⟩ else 0

private def eLast (k : Nat) : Fin (k + 1) → ℝ :=
  fun j => if j.1 < k then 0 else 1

include hw in
private lemma zExt_nonneg {k : Nat} (z : Fin k → V → ℝ) (hz : ∀ i v, 0 ≤ z i v) :
    ∀ j v, 0 ≤ zExt E x z j v := by
  intro j v; unfold zExt; split_ifs with h
  · exact hz ⟨j.1, h⟩ v.1
  · exact remBeta_nonneg E hw x v

omit [Fintype V] in
private lemma zExt_sum {k : Nat} (z : Fin k → V → ℝ) (hμ_eq : μ = fun v => ∑ i : Fin k, z i v) :
    (fun v : V' x => ∑ j : Fin (k + 1), zExt E x z j v) = μ' E μ x := by
  funext v
  rw [Fin.sum_univ_castSucc]
  have h1 : ∑ i : Fin k, zExt E x z i.castSucc v = μ v.1 := by
    rw [hμ_eq]; refine Finset.sum_congr rfl fun i _ => by simp [zExt, i.2]
  have h2 : zExt E x z (Fin.last k) v = remBeta E x v := by simp [zExt]
  rw [h1, h2]; rfl

omit [Fintype V] in
private lemma rVec_zExt_ext0 {k : Nat} (z : Fin k → V → ℝ) (η : Fin k → ℝ) :
    rVec (zExt E x z) (ext0 η) = fun v : V' x => rVec z η v.1 := by
  funext v; unfold rVec; rw [Fin.sum_univ_castSucc]
  have h1 : ∑ i : Fin k, ext0 η i.castSucc * zExt E x z i.castSucc v = ∑ i : Fin k, η i * z i v.1 :=
    Finset.sum_congr rfl fun i _ => by simp [ext0, zExt, i.2]
  have h2 : ext0 η (Fin.last k) * zExt E x z (Fin.last k) v = 0 := by simp [ext0]
  rw [h1, h2, add_zero]

omit [Fintype V] in
private lemma rVec_zExt_eLast {k : Nat} (z : Fin k → V → ℝ) :
    rVec (zExt E x z) (eLast k) = remBeta E x := by
  funext v; unfold rVec; rw [Fin.sum_univ_castSucc]
  have h1 : ∑ i : Fin k, eLast k i.castSucc * zExt E x z i.castSucc v = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [eLast, i.2]
  have h2 : eLast k (Fin.last k) * zExt E x z (Fin.last k) v = remBeta E x v := by simp [eLast, zExt]
  rw [h1, h2, zero_add]

private lemma rVec_zExt_mul_ext0 {k : Nat} (z : Fin k → V → ℝ) (η ζ : Fin k → ℝ) :
    rVec (zExt E x z) (fun j => ext0 η j * ext0 ζ j) =
      fun v : V' x => rVec z (fun i => η i * ζ i) v.1 := by
  have h : (fun j : Fin (k + 1) => ext0 η j * ext0 ζ j) = ext0 (fun i => η i * ζ i) := by
    funext j; unfold ext0; split_ifs <;> ring
  rw [h, rVec_zExt_ext0]

omit [Fintype V] in
private lemma rVec_zExt_ext0_eLast {k : Nat} (z : Fin k → V → ℝ) (η : Fin k → ℝ) :
    rVec (zExt E x z) (fun j => ext0 η j * eLast k j) = 0 := by
  funext v; unfold rVec; exact Finset.sum_eq_zero fun j _ => by
    dsimp only; unfold ext0 eLast; split_ifs <;> ring

omit [Fintype V] in
private lemma rVec_zExt_eLast_ext0 {k : Nat} (z : Fin k → V → ℝ) (η : Fin k → ℝ) :
    rVec (zExt E x z) (fun j => eLast k j * ext0 η j) = 0 := by
  funext v; unfold rVec; exact Finset.sum_eq_zero fun j _ => by
    dsimp only; unfold ext0 eLast; split_ifs <;> ring

include hc hw hμ in
private lemma eq_l0_hat {k : Nat} (z : Fin k → V → ℝ) (hz : ∀ i v, 0 ≤ z i v)
    (hμ_eq : μ = fun v => ∑ i : Fin k, z i v) (y' : V' x) (η : Fin k → ℝ) :
    let B' := rBv (remE E x) (zExt E x z) (remBeta E x) (indV y')
    B' (ext0 η) (ext0 (fun _ => 1)) =
      rLv (remE E x) (zExt E x z) (remBeta E x) (indV y') (ext0 η) ∧
    B' (ext0 η) (ext0 (fun _ => 1)) =
      rKv (remE E x) (μ' E μ x) (indV y') (remBeta E x) (fun v => rVec z η v.1) ∧
    B' (ext0 (fun _ => 1)) (ext0 η) =
      ∑ v : V, Phimat E μ x y'.1 v * rVec z η v := by
  intro B'
  have h1split : (fun _ : Fin (k + 1) => (1 : ℝ)) = fun j => ext0 (fun _ => 1) j + eLast k j := by
    funext j; unfold ext0 eLast; split_ifs <;> ring
  have hK0 (p q : V' x → ℝ) : rKv (remE E x) (μ' E μ x) (0 : V' x → ℝ) p q = 0 := by
    unfold rKv; exact Finset.sum_eq_zero fun _ _ => by simp
  have hright_last : B' (ext0 η) (eLast k) = 0 := by
    dsimp [B']; unfold rBv; dsimp only
    rw [zExt_sum E μ x z hμ_eq, rVec_zExt_ext0_eLast, hK0, zero_add,
        rVec_zExt_ext0, rVec_zExt_eLast]
    have hA : rAv (remE E x) (μ' E μ x) (remBeta E x) (indV y') (fun v => rVec z η v.1) (remBeta E x) =
        rAv (remE E x) (μ' E μ x) (remBeta E x) (fun v => rVec z η v.1) (indV y') (remBeta E x) := by
      rw [rAv_swap, rAv_symm12, rAv_symm34]
    linarith
  have hL_eq : rLv (remE E x) (zExt E x z) (remBeta E x) (indV y') (ext0 η) =
      B' (ext0 η) (ext0 (fun _ => 1)) := by
    unfold rLv; rw [h1split, rBv_bilin_add_right]
    dsimp only [B'] at hright_last ⊢; rw [hright_last, add_zero]
  have hL_K : B' (ext0 η) (ext0 (fun _ => 1)) =
      rKv (remE E x) (μ' E μ x) (indV y') (remBeta E x) (fun v => rVec z η v.1) := by
    rw [← hL_eq]; unfold rLv
    rw [rBv_one_right (remE E x) (hw_remE E hw x) (zExt E x z) (zExt_nonneg E hw x z hz)]
    rw [zExt_sum E μ x z hμ_eq, rVec_zExt_ext0]
  have hC_eq : B' (ext0 (fun _ => 1)) (ext0 η) = ∑ v : V, Phimat E μ x y'.1 v * rVec z η v := by
    have h1 := rBv_one_left (remE E x) (hw_remE E hw x) (zExt E x z) (zExt_nonneg E hw x z hz)
      (remBeta E x) (indV y') (ext0 η)
    dsimp only at h1; rw [zExt_sum E μ x z hμ_eq, rVec_zExt_ext0] at h1
    rw [h1split, rBv_bilin_add_left] at h1
    have hleft_last : B' (eLast k) (ext0 η) =
        rAv (remE E x) (μ' E μ x) (remBeta E x) (indV y') (remBeta E x) (fun v => rVec z η v.1) -
        rAv (remE E x) (μ' E μ x) (remBeta E x) (remBeta E x) (indV y') (fun v => rVec z η v.1) := by
      dsimp [B']; unfold rBv; dsimp only
      rw [zExt_sum E μ x z hμ_eq, rVec_zExt_eLast_ext0, hK0, zero_add,
          rVec_zExt_ext0, rVec_zExt_eLast]
    have hC1 : B' (ext0 (fun _ => 1)) (ext0 η) =
        rKv (remE E x) (μ' E μ x) (remBeta E x) (indV y') (fun v => rVec z η v.1) +
        rAv (remE E x) (μ' E μ x) (indV y') (fun v => rVec z η v.1) (remBeta E x) (remBeta E x) -
        rAv (remE E x) (μ' E μ x) (indV y') (remBeta E x) (fun v => rVec z η v.1) (remBeta E x) := by
      have hs1 : rAv (remE E x) (μ' E μ x) (remBeta E x) (remBeta E x) (indV y') (fun v => rVec z η v.1) =
          rAv (remE E x) (μ' E μ x) (indV y') (fun v => rVec z η v.1) (remBeta E x) (remBeta E x) :=
        rAv_swap _ _ _ _ _ _
      have hs2 : rAv (remE E x) (μ' E μ x) (remBeta E x) (indV y') (remBeta E x) (fun v => rVec z η v.1) =
          rAv (remE E x) (μ' E μ x) (indV y') (remBeta E x) (fun v => rVec z η v.1) (remBeta E x) := by
        rw [rAv_symm12, rAv_symm34]
      dsimp [B'] at hleft_last ⊢; linarith
    rw [hC1, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have hPhix : Phimat E μ x y'.1 x = 0 := by
      unfold Phimat; rw [Jmat_vx E hc hw μ hμ x y'.1, hvec_x, mul_one, sub_self]
    rw [hPhix, zero_mul, zero_add]
    have hR : ∑ v ∈ Finset.univ.erase x, Phimat E μ x y'.1 v * rVec z η v =
        ∑ v' : V' x, rVec z η v'.1 * Phimat E μ x y'.1 v'.1 := by
      refine Finset.sum_bij (fun v hv => ⟨v, (Finset.mem_erase.mp hv).1⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun u _ => ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
        (fun _ _ => by ring)
    rw [hR]
    simp_rw [Phimat_eq_formula E hc hw μ hμ x y', mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [← rKv_sum_right, ← rAv_sum2, ← rAv_sum3]
  exact ⟨hL_eq.symm, hL_K, hC_eq⟩

include hc hw hμ in
/-- Centeno's `lem:step` Equations `(eq:stepF)` and `(eq:stepl)` — 100% zero calculus! -/
private lemma lem_step_identities {k : Nat} (z : Fin k → V → ℝ) (hz : ∀ i v, 0 ≤ z i v)
    (hμ_eq : μ = fun v => ∑ i : Fin k, z i v) (y' : V' x) (ξ : Fin k → ℝ) :
    let B' := rBv (remE E x) (zExt E x z) (remBeta E x) (indV y')
    let Fhat := B' (ext0 ξ) (ext0 ξ)
    let lhat := B' (ext0 ξ) (ext0 (fun _ => 1))
    let cxi := B' (ext0 (fun _ => 1)) (ext0 ξ)
    let fval := B' (ext0 (fun _ => 1)) (ext0 (fun _ => 1))
    let q := hvec E μ x y'.1
    let hr := ∑ v : V, hvec E μ x v * rVec z ξ v
    (Sval E μ x) ^ 2 * rFv E z (indV x) (indV y'.1) ξ =
      Sval E μ x * Fhat + q * Psiform E μ x z ξ ξ - hr * cxi ∧
    (Sval E μ x) ^ 2 * rLv E z (indV x) (indV y'.1) ξ =
      Sval E μ x * lhat + hr * (q - fval) := by
  intro B' Fhat lhat cxi fval q hr
  have hS_pos := Sval_pos E hw μ hμ x
  have hS_ne := hS_pos.ne'
  have hl0 := eq_l0_hat E hc hw μ hμ x z hz hμ_eq y' ξ
  have hl0_1 := eq_l0_hat E hc hw μ hμ x z hz hμ_eq y' (fun _ => 1)
  have hq_eq : q = rMv (remE E x) (μ' E μ x) (remBeta E x) (indV y') := hvec_ne E μ x y'
  -- 1. `J_{yy} = q - fval` directly from `Jmat_row_sum` + `J = h hᵀ + Φ`!
  have hJyy : Jmat E μ x y'.1 y'.1 = q - fval := by
    have hrow := Jmat_row_sum E hc hw μ hμ x y'.1
    have hf_eq : fval = ∑ v : V, Phimat E μ x y'.1 v * μ v := by
      have hr1 : rVec z (fun _ => 1) = μ := by funext v; rw [hμ_eq]; simp [rVec]
      simpa [fval, B', hr1] using hl0_1.2.2
    have hJmu : ∑ j : V, Jmat E μ x y'.1 j * μ j = q * Tval E μ x + fval := by
      rw [hf_eq]
      have hqT : q * Tval E μ x = ∑ j : V, (q * hvec E μ x j) * μ j := by
        unfold Tval; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hqT, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by unfold Phimat; dsimp [q]; ring
    rw [Sval_eq_one_add_T] at hrow; dsimp [q] at hJmu ⊢; linarith
  -- 2. Prove `eq:stepl`: `S² * l_{xy}(ξ) = S * lhat + hr * (q - fval)`!
  have hstepl : (Sval E μ x) ^ 2 * rLv E z (indV x) (indV y'.1) ξ =
      Sval E μ x * lhat + hr * (q - fval) := by
    unfold rLv; rw [rBv_one_right E hw z hz (indV x) (indV y'.1) ξ]; rw [← hμ_eq]
    rw [rKv_indV_idx]; unfold rAv
    have hMyy : rM E μ y'.1 y'.1 = rM (remE E x) (μ' E μ x) y' y' + Jmat E μ x y'.1 y'.1 / Sval E μ x := by
      unfold Jmat; simp only [y'.2, ↓reduceDIte]; field_simp [hS_ne]; ring
    have h22_yy : Sval E μ x * r22v E μ (indV y'.1) (indV y'.1) (indV x) (rVec z ξ) =
        rVec z ξ x * rM (remE E x) (μ' E μ x) y' y' +
        r22v (remE E x) (μ' E μ x) (indV y') (indV y') (remBeta E x) (fun v => rVec z ξ v.1) := by
      have hL : r22v E μ (indV y'.1) (indV y'.1) (indV x) (rVec z ξ) =
          ∑ v : V, rVec z ξ v * r22 E μ y'.1 y'.1 x v := by
        rw [r22v_eq_nested, sum_indV_mul, sum_indV_mul, sum_indV_mul]
      rw [hL, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), mul_add]
      congr 1
      · rw [r22_swap, r22_remove_xx_norm E hc hw μ hμ x y' y']; field_simp [hS_ne]
      · rw [Finset.mul_sum]
        have hR : r22v (remE E x) (μ' E μ x) (indV y') (indV y') (remBeta E x) (fun v => rVec z ξ v.1) =
            ∑ v' : V' x, rVec z ξ v'.1 * ∑ u : V' x, remBeta E x u * r22 (remE E x) (μ' E μ x) u v' y' y' := by
          rw [r22v_eq_nested, sum_indV_mul, sum_indV_mul]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v' _ => Finset.sum_congr rfl fun u _ => by rw [r22_swap]; ring
        rw [hR]
        refine Finset.sum_bij (fun v hv => ⟨v, (Finset.mem_erase.mp hv).1⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun u _ => ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
          (fun v hv => ?_)
        dsimp only
        have h22v := r22_remove_x_abc_norm E hc hw μ hμ x ⟨v, (Finset.mem_erase.mp hv).1⟩ y' y'
        rw [r22_swap E μ y'.1 y'.1 x v]; linear_combination rVec z ξ v * h22v
    have hhr_sub : hr - rVec z ξ x = rMv (remE E x) (μ' E μ x) (remBeta E x) (fun v => rVec z ξ v.1) := by
      dsimp [hr]; rw [hvec_dot]; ring
    have hlhat_eq : lhat =
        rM (remE E x) (μ' E μ x) y' y' * rMv (remE E x) (μ' E μ x) (remBeta E x) (fun v => rVec z ξ v.1) -
        r22v (remE E x) (μ' E μ x) (indV y') (indV y') (remBeta E x) (fun v => rVec z ξ v.1) := by
      have h := hl0.2.1; dsimp [B', lhat] at h ⊢; rw [h, rKv_indV_idx]; unfold rAv; rw [rMv_indV_indV]
    rw [rMv_indV_indV, rMv_remove_x E hc hw μ hμ x, hMyy]
    rw [show (Sval E μ x) ^ 2 * ((rM (remE E x) (μ' E μ x) y' y' + Jmat E μ x y'.1 y'.1 / Sval E μ x) *
          (hr / Sval E μ x) - r22v E μ (indV y'.1) (indV y'.1) (indV x) (rVec z ξ)) =
        Sval E μ x * (rM (remE E x) (μ' E μ x) y' y' * hr -
          Sval E μ x * r22v E μ (indV y'.1) (indV y'.1) (indV x) (rVec z ξ)) +
          hr * Jmat E μ x y'.1 y'.1 by field_simp [hS_ne]; ring]
    rw [h22_yy, ← hJyy, hlhat_eq, ← hhr_sub]; ring
  -- 3. Prove `eq:stepF`: `S² * F_{xy}(ξ) = S * Fhat + q * Ψ(ξ, ξ) - hr * cxi`!
  have hstepF : (Sval E μ x) ^ 2 * rFv E z (indV x) (indV y'.1) ξ =
      Sval E μ x * Fhat + q * Psiform E μ x z ξ ξ - hr * cxi := by
    let s : V → ℝ := rVec z (fun i => ξ i * ξ i)
    let r : V → ℝ := rVec z ξ
    let s' : V' x → ℝ := fun v => s v.1
    let r' : V' x → ℝ := fun v => r v.1
    -- Eq `(eq:s1)`: `S² K_s(x, y) = S K'_s(β, y) + q ∑_v s_v J_{vv}`
    have hs1 : (Sval E μ x) ^ 2 * rKv E μ s (indV x) (indV y'.1) =
        Sval E μ x * rKv (remE E x) (μ' E μ x) s' (remBeta E x) (indV y') +
        q * ∑ v : V, Jmat E μ x v v * s v := by
      unfold rKv; rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
      rw [← Finset.add_sum_erase Finset.univ (fun v => Jmat E μ x v v * s v) (Finset.mem_univ x)]
      have hterm_x : (Sval E μ x) ^ 2 * (s x * rAv E μ (indV x) (indV x) (indV x) (indV y'.1)) =
          q * (Jmat E μ x x x * s x) := by
        unfold rAv; rw [rMv_indV_indV, rMv_indV_indV, r22v_indV, r22_self_zero, sub_zero,
          rM_remove_xx_norm E hc hw μ hμ x, rM_remove_x_any E hc hw μ hμ x y'.1,
          Jmat_xx E hc hw μ hμ x]
        dsimp [q]; field_simp [hS_ne]
      have hrest : ∑ v ∈ Finset.univ.erase x, (Sval E μ x) ^ 2 * (s v * rAv E μ (indV v) (indV v) (indV x) (indV y'.1)) =
          Sval E μ x * (∑ k : V' x, s' k * rAv (remE E x) (μ' E μ x) (indV k) (indV k) (remBeta E x) (indV y')) +
          q * ∑ v ∈ Finset.univ.erase x, Jmat E μ x v v * s v := by
        have hsum_eq : ∑ v ∈ Finset.univ.erase x, Jmat E μ x v v * s v =
            ∑ k : V' x, Jmat E μ x k.1 k.1 * s' k :=
          Finset.sum_bij (fun v hv => ⟨v, (Finset.mem_erase.mp hv).1⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun u _ => ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
            (fun _ _ => rfl)
        rw [hsum_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_bij (fun v hv => ⟨v, (Finset.mem_erase.mp hv).1⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun u _ => ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
          (fun v hv => ?_)
        let k : V' x := ⟨v, (Finset.mem_erase.mp hv).1⟩
        unfold rAv
        rw [rMv_indV_indV, rMv_indV_indV, r22v_indV, rM_remove_x_any E hc hw μ hμ x y'.1, rMv_indV_indV]
        have hMkk : rM E μ k.1 k.1 = rM (remE E x) (μ' E μ x) k k + Jmat E μ x k.1 k.1 / Sval E μ x := by
          unfold Jmat; simp only [k.2, ↓reduceDIte]; field_simp [hS_ne]; ring
        have h22k : Sval E μ x * r22 E μ k.1 k.1 x y'.1 =
            r22v (remE E x) (μ' E μ x) (indV k) (indV k) (remBeta E x) (indV y') := by
          rw [r22_swap, r22_remove_x_abc_norm E hc hw μ hμ x y' k k]
          rw [r22v_eq_nested, sum_indV_mul, sum_indV_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [sum_indV_mul]; rw [r22_swap]
        rw [hMkk, ← hq_eq]
        calc (Sval E μ x) ^ 2 * (s k.1 * ((rM (remE E x) (μ' E μ x) k k + Jmat E μ x k.1 k.1 / Sval E μ x) *
              (q / Sval E μ x) - r22 E μ k.1 k.1 x y'.1))
            = Sval E μ x * (s' k * (rM (remE E x) (μ' E μ x) k k * q - Sval E μ x * r22 E μ k.1 k.1 x y'.1)) +
              q * (Jmat E μ x k.1 k.1 * s' k) := by dsimp [s']; field_simp [hS_ne]; ring
          _ = _ := by rw [h22k]
      change (Sval E μ x) ^ 2 * (s x * rAv E μ (indV x) (indV x) (indV x) (indV y'.1)) +
          ∑ v ∈ Finset.univ.erase x, (Sval E μ x) ^ 2 * (s v * rAv E μ (indV v) (indV v) (indV x) (indV y'.1)) =
        Sval E μ x * (∑ k : V' x, s' k * rAv (remE E x) (μ' E μ x) (indV k) (indV k) (remBeta E x) (indV y')) +
          q * (Jmat E μ x x x * s x + ∑ v ∈ Finset.univ.erase x, Jmat E μ x v v * s v)
      rw [hterm_x, hrest]; ring
    -- Eq `(eq:s2)`: `S * ⟨x y | r r⟩ = ⟨β y | r' r'⟩'` and `S * ⟨x r | y r⟩ = ⟨β r' | y r'⟩' + r_x M'(y, r')`
    have hs2a : Sval E μ x * r22v E μ (indV x) (indV y'.1) r r =
        r22v (remE E x) (μ' E μ x) (remBeta E x) (indV y') r' r' := by
      have hL : r22v E μ (indV x) (indV y'.1) r r =
          ∑ a' : V' x, ∑ b' : V' x, r a'.1 * r b'.1 * r22 E μ x y'.1 a'.1 b'.1 := by
        rw [r22v_eq_nested, sum_indV_mul, sum_indV_mul]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
        have hzx : r x * ∑ l : V, r l * r22 E μ x y'.1 x l = 0 := by
          have h0 : ∑ l : V, r l * r22 E μ x y'.1 x l = 0 :=
            Finset.sum_eq_zero fun l _ => by rw [r22_self_zero, mul_zero]
          rw [h0, mul_zero]
        rw [hzx, zero_add]
        refine Finset.sum_bij (fun a ha => ⟨a, (Finset.mem_erase.mp ha).1⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun u _ => ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
          (fun a ha => ?_)
        rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
        have hzl : r a * (r x * r22 E μ x y'.1 a x) = 0 := by
          rw [r22_symm34, r22_self_zero, mul_zero, mul_zero]
        rw [hzl, zero_add]
        exact Finset.sum_bij (fun b hb => ⟨b, (Finset.mem_erase.mp hb).1⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun u _ => ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
          (fun _ _ => by ring)
      rw [hL, Finset.mul_sum]; simp_rw [Finset.mul_sum]
      have hR : r22v (remE E x) (μ' E μ x) (remBeta E x) (indV y') r' r' =
          ∑ a' : V' x, ∑ b' : V' x, r' a' * r' b' *
            ∑ u : V' x, remBeta E x u * r22 (remE E x) (μ' E μ x) u y' a' b' := by
        rw [r22v_eq_nested]
        simp_rw [sum_indV_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun u _ => by ring
      rw [hR]
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
      have h := r22_remove_x_abc_norm E hc hw μ hμ x y' a' b'
      dsimp [r']; linear_combination r a'.1 * r b'.1 * h
    have hs2b : Sval E μ x * r22v E μ (indV x) r (indV y'.1) r =
        r22v (remE E x) (μ' E μ x) (remBeta E x) r' (indV y') r' +
        r x * rMv (remE E x) (μ' E μ x) (indV y') r' := by
      have hL : r22v E μ (indV x) r (indV y'.1) r =
          r x * (∑ b' : V' x, r b'.1 * r22 E μ x x y'.1 b'.1) +
          ∑ a' : V' x, ∑ b' : V' x, r a'.1 * r b'.1 * r22 E μ x a'.1 y'.1 b'.1 := by
        rw [r22v_eq_nested, sum_indV_mul]
        simp_rw [sum_indV_mul]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
        congr 1
        · congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), r22_symm34 E μ x x y'.1 x,
              r22_self_zero, mul_zero, zero_add]
          refine Finset.sum_bij (fun b hb => ⟨b, (Finset.mem_erase.mp hb).1⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun u _ => ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
            (fun _ _ => rfl)
        · refine Finset.sum_bij (fun a ha => ⟨a, (Finset.mem_erase.mp ha).1⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun u _ => ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
            (fun a ha => ?_)
          rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), r22_symm34 E μ x a y'.1 x,
              r22_self_zero, mul_zero, mul_zero, zero_add]
          exact Finset.sum_bij (fun b hb => ⟨b, (Finset.mem_erase.mp hb).1⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun u _ => ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
            (fun _ _ => by ring)
      rw [hL, mul_add]
      have hpart1 : Sval E μ x * (r x * ∑ b' : V' x, r b'.1 * r22 E μ x x y'.1 b'.1) =
          r x * rMv (remE E x) (μ' E μ x) (indV y') r' := by
        rw [rMv_eq_nested, sum_indV_mul]
        have hpull : Sval E μ x * (r x * ∑ b' : V' x, r b'.1 * r22 E μ x x y'.1 b'.1) =
            r x * ∑ b' : V' x, r b'.1 * (Sval E μ x * r22 E μ x x y'.1 b'.1) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b' _ => by ring
        rw [hpull]; congr 1
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [r22_remove_xx_norm E hc hw μ hμ x y' b']; dsimp [r']; field_simp [hS_ne]
      have hpart2 : Sval E μ x * (∑ a' : V' x, ∑ b' : V' x, r a'.1 * r b'.1 * r22 E μ x a'.1 y'.1 b'.1) =
          r22v (remE E x) (μ' E μ x) (remBeta E x) r' (indV y') r' := by
        rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
        have hR : r22v (remE E x) (μ' E μ x) (remBeta E x) r' (indV y') r' =
            ∑ a' : V' x, ∑ b' : V' x, r' a' * r' b' *
              ∑ u : V' x, remBeta E x u * r22 (remE E x) (μ' E μ x) u a' y' b' := by
          rw [r22v_eq_nested]
          simp_rw [sum_indV_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun u _ => by ring
        rw [hR]
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
        have h := r22_remove_x_abc_norm E hc hw μ hμ x a' y' b'
        dsimp [r']; linear_combination r a'.1 * r b'.1 * h
      rw [hpart1, hpart2]; ring
    -- `M = M' + J / S` for `M(r, r)` and `M(y, r)`:
    have hMrr : Sval E μ x * rMv E μ r r =
        Sval E μ x * rMv (remE E x) (μ' E μ x) r' r' + ∑ i : V, ∑ j : V, r i * r j * Jmat E μ x i j := by
      have hsub : ∑ i : V, ∑ j : V, r i * r j * Jmat E μ x i j =
          Sval E μ x * rMv E μ r r - Sval E μ x * rMv (remE E x) (μ' E μ x) r' r' := by
        unfold Jmat rMv
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
          have hz1 : ∑ j : V, r x * r j * (Sval E μ x * if hx : x = x then 0 else
              if hj : j = x then 0 else rM (remE E x) (μ' E μ x) ⟨x, hx⟩ ⟨j, hj⟩) = 0 :=
            Finset.sum_eq_zero fun j _ => by simp
          rw [hz1, zero_add]
          refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun u _ => ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
            (fun i hi => ?_)
          have hix : i ≠ x := (Finset.mem_erase.mp hi).1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
          simp only [hix, ↓reduceDIte, mul_zero, zero_add]
          refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun u _ => ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
            (fun j hj => by simp only [(Finset.mem_erase.mp hj).1, ↓reduceDIte]; dsimp [r']; ring)
      linarith
    have hMyr : Sval E μ x * rMv E μ (indV y'.1) r =
        Sval E μ x * rMv (remE E x) (μ' E μ x) (indV y') r' + ∑ j : V, Jmat E μ x y'.1 j * r j := by
      rw [rMv_sum_right E μ (indV y'.1) r, rMv_sum_right (remE E x) (μ' E μ x) (indV y') r']
      simp_rw [rMv_indV_indV, Finset.mul_sum]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
          ← Finset.add_sum_erase Finset.univ (fun j => Jmat E μ x y'.1 j * r j) (Finset.mem_univ x)]
      have hx_eq : Sval E μ x * (r x * rM E μ y'.1 x) = Jmat E μ x y'.1 x * r x := by
        unfold Jmat; simp only [y'.2, ↓reduceDIte, sub_zero]; ring
      rw [hx_eq]
      have hrest : ∑ j ∈ Finset.univ.erase x, Sval E μ x * (r j * rM E μ y'.1 j) =
          (∑ j' : V' x, Sval E μ x * (r' j' * rM (remE E x) (μ' E μ x) y' j')) +
          ∑ j ∈ Finset.univ.erase x, Jmat E μ x y'.1 j * r j := by
        have hsum_eq : ∑ j ∈ Finset.univ.erase x, Jmat E μ x y'.1 j * r j =
            ∑ j' : V' x, Jmat E μ x y'.1 j'.1 * r' j' :=
          Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun u _ => ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
            (fun _ _ => rfl)
        rw [hsum_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun u _ => ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
          (fun j hj => ?_)
        have hjx : j ≠ x := (Finset.mem_erase.mp hj).1
        unfold Jmat; simp only [y'.2, hjx, ↓reduceDIte]; dsimp [r']; ring
      rw [hrest]; ring
    -- Combine `J = h hᵀ + Φ` on `(r, r)` and `(y', r)`:
    have hJrr : ∑ i : V, ∑ j : V, r i * r j * Jmat E μ x i j =
        hr ^ 2 + ∑ i : V, ∑ j : V, r i * r j * Phimat E μ x i j := by
      have hsq : hr ^ 2 = ∑ i : V, ∑ j : V, r i * r j * (hvec E μ x i * hvec E μ x j) := by
        dsimp [hr, r]; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsq]; simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by unfold Phimat; ring
    have hJyr : ∑ j : V, Jmat E μ x y'.1 j * r j = q * hr + cxi := by
      have hc_eq : cxi = ∑ j : V, Phimat E μ x y'.1 j * r j := hl0.2.2
      rw [hc_eq]; dsimp [hr, q]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by unfold Phimat; ring
    have hhr_sub : hr - r x = rMv (remE E x) (μ' E μ x) (remBeta E x) r' := by
      dsimp [hr, r, r']; rw [hvec_dot]; ring
    have hFhat_eq : Fhat =
        rKv (remE E x) (μ' E μ x) s' (remBeta E x) (indV y') +
        (q * rMv (remE E x) (μ' E μ x) r' r' - r22v (remE E x) (μ' E μ x) (remBeta E x) (indV y') r' r') -
        ((hr - r x) * rMv (remE E x) (μ' E μ x) (indV y') r' -
          r22v (remE E x) (μ' E μ x) (remBeta E x) r' (indV y') r') := by
      dsimp [Fhat, B']; unfold rBv; dsimp only
      rw [zExt_sum E μ x z hμ_eq, rVec_zExt_mul_ext0, rVec_zExt_ext0]
      unfold rAv; rw [← hq_eq, ← hhr_sub]
    have hA_diff : (Sval E μ x) ^ 2 * (rAv E μ (indV x) (indV y'.1) r r - rAv E μ (indV x) r (indV y'.1) r) =
        Sval E μ x * ((q * rMv (remE E x) (μ' E μ x) r' r' - r22v (remE E x) (μ' E μ x) (remBeta E x) (indV y') r' r') -
          ((hr - r x) * rMv (remE E x) (μ' E μ x) (indV y') r' -
            r22v (remE E x) (μ' E μ x) (remBeta E x) r' (indV y') r')) +
        q * (∑ i : V, ∑ j : V, r i * r j * Phimat E μ x i j) - hr * cxi := by
      unfold rAv
      rw [rMv_indV_indV, rM_remove_x_any E hc hw μ hμ x y'.1, rMv_remove_x E hc hw μ hμ x r]
      have hmid : (Sval E μ x) ^ 2 * ((q / Sval E μ x * rMv E μ r r - r22v E μ (indV x) (indV y'.1) r r) -
            (hr / Sval E μ x * rMv E μ (indV y'.1) r - r22v E μ (indV x) r (indV y'.1) r)) =
          q * (Sval E μ x * rMv E μ r r) - Sval E μ x * (Sval E μ x * r22v E μ (indV x) (indV y'.1) r r) -
          hr * (Sval E μ x * rMv E μ (indV y'.1) r) + Sval E μ x * (Sval E μ x * r22v E μ (indV x) r (indV y'.1) r) := by
        field_simp [hS_ne]; ring
      change (Sval E μ x) ^ 2 * ((q / Sval E μ x * rMv E μ r r - r22v E μ (indV x) (indV y'.1) r r) -
            (hr / Sval E μ x * rMv E μ (indV y'.1) r - r22v E μ (indV x) r (indV y'.1) r)) = _
      rw [hmid, hMrr, hMyr, hs2a, hs2b, hJrr, hJyr]; ring
    unfold rFv rBv Psiform; dsimp only; rw [← hμ_eq]
    change (Sval E μ x) ^ 2 * (rKv E μ s (indV x) (indV y'.1) + rAv E μ (indV x) (indV y'.1) r r -
        rAv E μ (indV x) r (indV y'.1) r) = _
    have hlin : (Sval E μ x) ^ 2 * (rKv E μ s (indV x) (indV y'.1) + rAv E μ (indV x) (indV y'.1) r r -
        rAv E μ (indV x) r (indV y'.1) r) =
        (Sval E μ x) ^ 2 * rKv E μ s (indV x) (indV y'.1) +
        (Sval E μ x) ^ 2 * (rAv E μ (indV x) (indV y'.1) r r - rAv E μ (indV x) r (indV y'.1) r) := by ring
    rw [hlin, hs1, hA_diff, hFhat_eq]; dsimp [s, r]; ring
  exact ⟨hstepF, hstepl⟩

end VertexRemovalStep

end CentenoAlgebra

/-! ### Part 3: Full Inductive Proof of Centeno's `Proposition prop:real` -/

universe u

private lemma prop_real_step_alg (S T q F1 L1 F0 L0 g Psi F_xy L_xy M_xy : ℝ)
    (hS_pos : 0 < S) (hT_nn : 0 ≤ T) (hST : S = 1 + T) (hq_nn : 0 ≤ q)
    (hMxy : M_xy = q / S)
    (hF1_nn : 0 ≤ F1) (hL1 : L1 ^ 2 ≤ 2 * q * F1)
    (hF0_nn : 0 ≤ F0) (hL0 : L0 ^ 2 ≤ 2 * q * F0)
    (hPsi : T * g ^ 2 ≤ Psi)
    (hfinalF : S ^ 2 * F_xy = F1 + T * (F0 + g * L0 + q * g ^ 2) + q * (Psi - T * g ^ 2))
    (hfinall : S ^ 2 * L_xy = L1 + T * (L0 + q * g)) :
    0 ≤ F_xy ∧ L_xy ^ 2 ≤ 2 * M_xy * F_xy := by
  have hS_ne : S ≠ 0 := hS_pos.ne'
  rcases eq_or_lt_of_le hq_nn with hq0 | hq_pos
  · have hl10 : L1 = 0 := by nlinarith
    have hl00 : L0 = 0 := by nlinarith
    have hL_zero : L_xy = 0 := by
      have h : S ^ 2 * L_xy = 0 := by rw [hfinall, hl10, hl00, ← hq0]; ring
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hS_ne)
    have hF_nn : 0 ≤ F_xy := by
      have h : 0 ≤ S ^ 2 * F_xy := by rw [hfinalF, hl00, ← hq0]; nlinarith
      exact nonneg_of_mul_nonneg_right h (sq_pos_of_pos hS_pos)
    exact ⟨hF_nn, by rw [hL_zero, hMxy, ← hq0]; simp⟩
  · have h2q : 0 < 2 * q := by linarith
    have hquad : (L0 + q * g) ^ 2 ≤ 2 * q * (F0 + g * L0 + q * g ^ 2) := by
      nlinarith [sq_nonneg (q * g)]
    have h2qS2F : L1 ^ 2 + T * (L0 + q * g) ^ 2 ≤ 2 * q * (S ^ 2 * F_xy) := by
      have h3 : 0 ≤ 2 * q * (q * (Psi - T * g ^ 2)) := by
        exact mul_nonneg h2q.le (mul_nonneg hq_pos.le (sub_nonneg.mpr hPsi))
      have h2 : T * (L0 + q * g) ^ 2 ≤ T * (2 * q * (F0 + g * L0 + q * g ^ 2)) :=
        mul_le_mul_of_nonneg_left hquad hT_nn
      rw [hfinalF]
      nlinarith
    have hF_nn : 0 ≤ F_xy := by
      have hnum : 0 ≤ L1 ^ 2 + T * (L0 + q * g) ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg hT_nn (sq_nonneg _))
      have hS2F_nn : 0 ≤ S ^ 2 * F_xy := by nlinarith
      exact nonneg_of_mul_nonneg_right hS2F_nn (sq_pos_of_pos hS_pos)
    refine ⟨hF_nn, ?_⟩
    rw [hMxy]
    have hcs : (S ^ 2 * L_xy) ^ 2 ≤ S * (L1 ^ 2 + T * (L0 + q * g) ^ 2) := by
      rw [hfinall, hST]
      have hdiff : (1 + T) * (L1 ^ 2 + T * (L0 + q * g) ^ 2) -
          (L1 + T * (L0 + q * g)) ^ 2 = T * (L1 - (L0 + q * g)) ^ 2 := by ring
      have hnn := mul_nonneg hT_nn (sq_nonneg (L1 - (L0 + q * g)))
      linarith
    have hmul : (S ^ 2 * L_xy) ^ 2 ≤ 2 * q * S * (S ^ 2 * F_xy) := by
      have hA : S * (L1 ^ 2 + T * (L0 + q * g) ^ 2) ≤ S * (2 * q * (S ^ 2 * F_xy)) :=
        mul_le_mul_of_nonneg_left h2qS2F hS_pos.le
      linarith
    have hS4 : 0 < S ^ 4 := pow_pos hS_pos 4
    have hfin : S ^ 4 * L_xy ^ 2 ≤ S ^ 4 * (2 * (q / S) * F_xy) := by
      have hR : S ^ 4 * (2 * (q / S) * F_xy) = 2 * q * S * (S ^ 2 * F_xy) := by
        field_simp [hS_ne]
      have hL : S ^ 4 * L_xy ^ 2 = (S ^ 2 * L_xy) ^ 2 := by ring
      rw [hL, hR]; exact hmul
    exact le_of_mul_le_mul_left hfin hS4

private lemma prop_real_ind :
    ∀ (n : Nat) {V : Type u} [Fintype V] [DecidableEq V],
      Fintype.card V = n →
      ∀ {k : Nat} (E : List (WEdge V)), cleanW E → (∀ e ∈ E, 0 ≤ e.2.2) →
        ∀ (z : Fin k → V → ℝ), (∀ i v, 0 ≤ z i v) → ∀ (x y : V) (ξ : Fin k → ℝ),
        let μ : V → ℝ := fun v => ∑ i : Fin k, z i v
        0 ≤ rFv E z (indV x) (indV y) ξ ∧
        (rLv E z (indV x) (indV y) ξ) ^ 2 ≤ 2 * rM E μ x y * rFv E z (indV x) (indV y) ξ := by
  intro n
  induction n with
  | zero =>
    intro V _ _ hcard _ _ _ _ _ _ x
    exact absurd (Fintype.card_pos_iff.mpr ⟨x⟩) (by omega)
  | succ m ih =>
    intro V _ _ hcard k E hc hw z hz x y ξ μ
    have hμ : ∀ v, 0 ≤ μ v := fun v => Finset.sum_nonneg fun i _ => hz i v
    by_cases hxy : y = x
    · rcases hxy.symm with rfl
      exact prop_real_diag E hc hw μ hμ x z hz rfl ξ
    · let y' : {v : V // v ≠ x} := ⟨y, hxy⟩
      have hcard' : Fintype.card {v : V // v ≠ x} = m := by
        rw [Fintype.card_subtype]
        have hf : Finset.univ.filter (fun v : V => v ≠ x) = Finset.univ.erase x := by
          ext v; simp
        rw [hf, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hcard]; simp
      have hIH (η : Fin k → ℝ) :
          0 ≤ rFv (remE E x) (zExt E x z) (remBeta E x) (indV y') (ext0 η) ∧
          (rLv (remE E x) (zExt E x z) (remBeta E x) (indV y') (ext0 η)) ^ 2 ≤
            2 * rMv (remE E x) (μ' E μ x) (remBeta E x) (indV y') *
              rFv (remE E x) (zExt E x z) (remBeta E x) (indV y') (ext0 η) := by
        have hcomb := combine_first_slot (remE E x) (hw_remE E hw x) (zExt E x z)
          (zExt_nonneg E hw x z hz) (remBeta E x) (remBeta_nonneg E hw x) y' (ext0 η)
          (fun i => ih hcard' (remE E x) (cleanW_remE E hc x) (hw_remE E hw x)
            (zExt E x z) (zExt_nonneg E hw x z hz) i y' (ext0 η))
        dsimp only at hcomb; rwa [zExt_sum E μ x z rfl] at hcomb
      let B' := rBv (remE E x) (zExt E x z) (remBeta E x) (indV y')
      let Fhat (η : Fin k → ℝ) := B' (ext0 η) (ext0 η)
      let lhat (η : Fin k → ℝ) := B' (ext0 η) (ext0 (fun _ => 1))
      let cxi := B' (ext0 (fun _ => 1)) (ext0 ξ)
      let fval := B' (ext0 (fun _ => 1)) (ext0 (fun _ => 1))
      let q := hvec E μ x y
      let T := Tval E μ x
      let S := Sval E μ x
      have hS_pos : 0 < S := Sval_pos E hw μ hμ x
      have hT_nn : 0 ≤ T := Tval_nonneg E hw μ hμ x
      have hST : S = 1 + T := Sval_eq_one_add_T E μ x
      have hq_nn : 0 ≤ q := hvec_nonneg E hw μ hμ x y
      have hq_M : q = rMv (remE E x) (μ' E μ x) (remBeta E x) (indV y') := hvec_ne E μ x y'
      have hMxy : rM E μ x y = q / S := rM_remove_x_any E hc hw μ hμ x y
      have hIH_hat (η : Fin k → ℝ) : 0 ≤ Fhat η ∧ (lhat η) ^ 2 ≤ 2 * q * Fhat η := by
        have h1 := hIH η
        have hl := (eq_l0_hat E hc hw μ hμ x z hz rfl y' η).1
        rw [← hl, ← hq_M] at h1; exact h1
      obtain ⟨g, hhr, hPsi⟩ := exists_g_Psiform E hc hw μ hμ x z hz rfl ξ
      obtain ⟨hstepF, hstepl⟩ := lem_step_identities E hc hw μ hμ x z hz rfl y' ξ
      let ξ₀ : Fin k → ℝ := fun i => ξ i - g
      have hext0_sub : ext0 ξ₀ = fun j => ext0 ξ j + (-g) * ext0 (fun _ => 1) j := by
        funext j; unfold ext0 ξ₀; split_ifs <;> ring
      have hF0 : Fhat ξ₀ = Fhat ξ - g * (lhat ξ + cxi) + g ^ 2 * fval := by
        dsimp [Fhat, lhat, cxi, fval, B']
        rw [hext0_sub, rBv_bilin_add_left, rBv_bilin_add_right, rBv_bilin_add_right,
            rBv_bilin_smul_left, rBv_bilin_smul_right, rBv_bilin_smul_right, rBv_bilin_smul_left]
        ring
      have hl0 : lhat ξ₀ = lhat ξ - g * fval := by
        dsimp [lhat, fval, B']
        rw [hext0_sub, rBv_bilin_add_left, rBv_bilin_smul_left]; ring
      have hfinalF : S ^ 2 * rFv E z (indV x) (indV y) ξ =
          Fhat ξ + T * (Fhat ξ₀ + g * lhat ξ₀ + q * g ^ 2) + q * (Psiform E μ x z ξ ξ - T * g ^ 2) := by
        change S ^ 2 * rFv E z (indV x) (indV y'.1) ξ = _
        have hstepF' : S ^ 2 * rFv E z (indV x) (indV y'.1) ξ =
            S * Fhat ξ + q * Psiform E μ x z ξ ξ - (g * T) * cxi := by
          simpa [S, Fhat, q, cxi, B', hhr] using hstepF
        rw [hstepF', hST, hF0, hl0]; ring
      have hfinall : S ^ 2 * rLv E z (indV x) (indV y) ξ =
          lhat ξ + T * (lhat ξ₀ + q * g) := by
        change S ^ 2 * rLv E z (indV x) (indV y'.1) ξ = _
        have hstepl' : S ^ 2 * rLv E z (indV x) (indV y'.1) ξ =
            S * lhat ξ + (g * T) * (q - fval) := by
          simpa [S, lhat, q, fval, B', hhr] using hstepl
        rw [hstepl', hST, hl0]; ring
      have h1 := hIH_hat ξ
      have h0 := hIH_hat ξ₀
      exact prop_real_step_alg S T q (Fhat ξ) (lhat ξ) (Fhat ξ₀) (lhat ξ₀) g
        (Psiform E μ x z ξ ξ) (rFv E z (indV x) (indV y) ξ) (rLv E z (indV x) (indV y) ξ)
        (rM E μ x y) hS_pos hT_nn hST hq_nn hMxy h1.1 h1.2 h0.1 h0.2 hPsi hfinalF hfinall

/-- **Centeno's Proposition `prop:real`**: for every clean nonnegative weighted graph `(V, E)`,
    every nonnegative splitting `μ = ∑_{i : Fin k} z_i`, all `x, y : V`, and all `ξ : Fin k → ℝ`:
    `0 ≤ F_{xy}(ξ)` and `l_{xy}(ξ)² ≤ 2 M_{xy} F_{xy}(ξ)`. -/
theorem prop_real {V : Type u} [Fintype V] [DecidableEq V] {k : Nat}
    (E : List (WEdge V)) (hc : cleanW E) (hw : ∀ e ∈ E, 0 ≤ e.2.2)
    (z : Fin k → V → ℝ) (hz : ∀ i v, 0 ≤ z i v) (x y : V) (ξ : Fin k → ℝ) :
    let μ : V → ℝ := fun v => ∑ i : Fin k, z i v
    0 ≤ rFv E z (indV x) (indV y) ξ ∧
    (rLv E z (indV x) (indV y) ξ) ^ 2 ≤ 2 * rM E μ x y * rFv E z (indV x) (indV y) ξ :=
  prop_real_ind (Fintype.card V) rfl E hc hw z hz x y ξ

/-! ### Part 4: Centeno's `Theorem thm:matrix` & `Corollary cor:used` -/

section MatrixInequality

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Centeno's four-terminal pair invariant `ρ = A(a b | c d)`. -/
noncomputable def centenoRho (E : List (WEdge V)) (a b c d : V → ℝ) : ℝ :=
  rAv E (fun v => a v + b v + c v + d v) a b c d

/-- Centeno's four-terminal pair invariant `σ = A(a c | b d)`. -/
noncomputable def centenoSigma (E : List (WEdge V)) (a b c d : V → ℝ) : ℝ :=
  rAv E (fun v => a v + b v + c v + d v) a c b d

/-- Centeno's four-terminal pair invariant `τ = A(a d | b c)`. -/
noncomputable def centenoTau (E : List (WEdge V)) (a b c d : V → ℝ) : ℝ :=
  rAv E (fun v => a v + b v + c v + d v) a d b c

/-- Centeno's triple invariant `n_{abc} = ⟨a b c⟩ - A(a b | a c) - A(a b | b c) - A(a c | b c)`. -/
noncomputable def centenoN3 (E : List (WEdge V)) (μ a b c : V → ℝ) : ℝ :=
  r3v E μ a b c - rAv E μ a b a c - rAv E μ a b b c - rAv E μ a c b c

/-- **Centeno's Theorem `thm:matrix`** (Section 4 of `centeno.tex`):
    for every clean nonnegative weighted graph `(V, E)` and nonnegative terminal-attachment
    vectors `a, b, c, d : V → ℝ`, the 2×2 matrix
    `[[n_abc - ρ, (2ρ - σ - τ)/2], [(2ρ - σ - τ)/2, n_abd - ρ]]`
    is positive semidefinite:
    `0 ≤ (n_abc - ρ) s² + (2 ρ - σ - τ) s t + (n_abd - ρ) t²` for all `s, t : ℝ`! -/
theorem centeno_matrix_ineq (E : List (WEdge V)) (hc : cleanW E) (hw : ∀ e ∈ E, 0 ≤ e.2.2)
    (a b c d : V → ℝ) (ha : ∀ v, 0 ≤ a v) (hb : ∀ v, 0 ≤ b v)
    (hc' : ∀ v, 0 ≤ c v) (hd : ∀ v, 0 ≤ d v) (s t : ℝ) :
    let μ : V → ℝ := fun v => a v + b v + c v + d v
    let ρ := centenoRho E a b c d
    let σ := centenoSigma E a b c d
    let τ := centenoTau E a b c d
    let n_abc := centenoN3 E μ a b c
    let n_abd := centenoN3 E μ a b d
    0 ≤ (n_abc - ρ) * s ^ 2 + (2 * ρ - σ - τ) * s * t + (n_abd - ρ) * t ^ 2 := by
  intro μ ρ σ τ n_abc n_abd
  have hμ : ∀ v, 0 ≤ μ v := fun v => add_nonneg (add_nonneg (add_nonneg (ha v) (hb v)) (hc' v)) (hd v)
  let z : Fin 4 → V → ℝ := fun i =>
    match i with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => c
    | ⟨3, _⟩ => d
  let ξ : Fin 4 → ℝ := fun i =>
    match i with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => s
    | ⟨3, _⟩ => t
  have hz : ∀ i v, 0 ≤ z i v := by
    intro i v; fin_cases i
    · exact ha v
    · exact hb v
    · exact hc' v
    · exact hd v
  have hμ_sum : (fun v => ∑ i : Fin 4, z i v) = μ := by
    funext v; simp [Fin.sum_univ_four, z, μ]
  have hr_eq : rVec z ξ = fun v => s * c v + t * d v := by
    funext v; simp [rVec, Fin.sum_univ_four, z, ξ]
  have hr2_eq : rVec z (fun i => ξ i * ξ i) = fun v => s ^ 2 * c v + t ^ 2 * d v := by
    funext v; simp [rVec, Fin.sum_univ_four, z, ξ]; ring
  have hF_nn : 0 ≤ rFv E z a b ξ := by
    rw [rFv_sum_x]
    refine Finset.sum_nonneg fun i _ => mul_nonneg (ha i) ?_
    rw [rFv_sum_y]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hb j) (prop_real E hc hw z hz i j ξ).1
  have hF_expand : rFv E z a b ξ =
      (n_abc - ρ) * s ^ 2 + (2 * ρ - σ - τ) * s * t + (n_abd - ρ) * t ^ 2 := by
    unfold rFv rBv; dsimp only; rw [hμ_sum, hr_eq, hr2_eq]
    rw [rKv_add_idx, rKv_smul_idx, rKv_smul_idx]
    rw [rAv_add3, rAv_add4, rAv_add4, rAv_smul3, rAv_smul4, rAv_smul3, rAv_smul4,
        rAv_smul3, rAv_smul4, rAv_smul3, rAv_smul4]
    rw [rAv_add2, rAv_add4, rAv_add4, rAv_smul2, rAv_smul4, rAv_smul2, rAv_smul4,
        rAv_smul2, rAv_smul4, rAv_smul2, rAv_smul4]
    have hKc : rKv E μ c a b = r3v E μ a b c - rAv E μ a b c μ := by
      linarith [rA_mu_eq E hw μ hμ a b c]
    have hKd : rKv E μ d a b = r3v E μ a b d - rAv E μ a b d μ := by
      linarith [rA_mu_eq E hw μ hμ a b d]
    have hAcμ : rAv E μ a b c μ =
        rAv E μ a b c a + rAv E μ a b c b + rAv E μ a b c c + rAv E μ a b c d := by
      have hμ' : μ = fun v => (a v + b v + c v) + d v := rfl
      have h1 : (fun v => a v + b v + c v) = fun v => (a v + b v) + c v := rfl
      rw [hμ', rAv_add4, h1, rAv_add4, rAv_add4]
    have hAdμ : rAv E μ a b d μ =
        rAv E μ a b d a + rAv E μ a b d b + rAv E μ a b d c + rAv E μ a b d d := by
      have hμ' : μ = fun v => (a v + b v + c v) + d v := rfl
      have h1 : (fun v => a v + b v + c v) = fun v => (a v + b v) + c v := rfl
      rw [hμ', rAv_add4, h1, rAv_add4, rAv_add4]
    have hsym1 : rAv E μ a b c a = rAv E μ a b a c := rAv_symm34 _ _ _ _ _ _
    have hsym2 : rAv E μ a b c b = rAv E μ a b b c := rAv_symm34 _ _ _ _ _ _
    have hsym3 : rAv E μ a b d a = rAv E μ a b a d := rAv_symm34 _ _ _ _ _ _
    have hsym4 : rAv E μ a b d b = rAv E μ a b b d := rAv_symm34 _ _ _ _ _ _
    have hsym5 : rAv E μ a b d c = rAv E μ a b c d := rAv_symm34 _ _ _ _ _ _
    have hsym6 : rAv E μ a c b c = rAv E μ a c b c := rfl
    have hsym7 : rAv E μ a d b d = rAv E μ a d b d := rfl
    have hsym8 : rAv E μ a c b d = σ := rfl
    have hsym9 : rAv E μ a d b c = τ := rfl
    dsimp [n_abc, n_abd, centenoN3, ρ, σ, τ, centenoRho, centenoSigma, centenoTau] at *
    rw [hKc, hKd, hAcμ, hAdμ, hsym1, hsym2, hsym3, hsym4, hsym5]
    ring
  rwa [← hF_expand]

/-- **Centeno's Corollary `cor:used`**:
    1. `0 ≤ n_abc - ρ` and `0 ≤ n_abd - ρ`,
    2. `(2 ρ - σ - τ)² ≤ 4 (n_abc - ρ) (n_abd - ρ)`,
    3. `0 ≤ n_abc + n_abd - σ - τ`! -/
theorem centeno_cor_used (E : List (WEdge V)) (hc : cleanW E) (hw : ∀ e ∈ E, 0 ≤ e.2.2)
    (a b c d : V → ℝ) (ha : ∀ v, 0 ≤ a v) (hb : ∀ v, 0 ≤ b v)
    (hc' : ∀ v, 0 ≤ c v) (hd : ∀ v, 0 ≤ d v) :
    let μ : V → ℝ := fun v => a v + b v + c v + d v
    let ρ := centenoRho E a b c d
    let σ := centenoSigma E a b c d
    let τ := centenoTau E a b c d
    let n_abc := centenoN3 E μ a b c
    let n_abd := centenoN3 E μ a b d
    0 ≤ n_abc - ρ ∧ 0 ≤ n_abd - ρ ∧
    (2 * ρ - σ - τ) ^ 2 ≤ 4 * (n_abc - ρ) * (n_abd - ρ) ∧
    0 ≤ n_abc + n_abd - σ - τ := by
  intro μ ρ σ τ n_abc n_abd
  have hQ (s t : ℝ) : 0 ≤ (n_abc - ρ) * s ^ 2 + (2 * ρ - σ - τ) * s * t + (n_abd - ρ) * t ^ 2 :=
    centeno_matrix_ineq E hc hw a b c d ha hb hc' hd s t
  have hA : 0 ≤ n_abc - ρ := by simpa using hQ 1 0
  have hC : 0 ≤ n_abd - ρ := by simpa using hQ 0 1
  have hsum : 0 ≤ n_abc + n_abd - σ - τ := by
    have h11 := hQ 1 1; linarith
  have hdisc : (2 * ρ - σ - τ) ^ 2 ≤ 4 * (n_abc - ρ) * (n_abd - ρ) := by
    let A := n_abc - ρ
    let B := 2 * ρ - σ - τ
    let C := n_abd - ρ
    rcases eq_or_lt_of_le hA with hA0 | hA_pos
    · have hB0 : B = 0 := by
        by_contra hBne
        have h := hQ (-(C + 1) / B) 1
        have hA0' : A = 0 := hA0.symm
        change 0 ≤ A * (-(C + 1) / B) ^ 2 + B * (-(C + 1) / B) * 1 + C * 1 ^ 2 at h
        rw [hA0'] at h
        have hsimp : 0 * (-(C + 1) / B) ^ 2 + B * (-(C + 1) / B) * 1 + C * 1 ^ 2 = -1 := by
          field_simp [hBne]; ring
        linarith
      have hA0' : A = 0 := hA0.symm
      change B ^ 2 ≤ 4 * A * C; rw [hB0, hA0']; norm_num
    · have h := hQ (-B) (2 * A)
      change 0 ≤ A * (-B) ^ 2 + B * (-B) * (2 * A) + C * (2 * A) ^ 2 at h
      have hfac : A * (-B) ^ 2 + B * (-B) * (2 * A) + C * (2 * A) ^ 2 = A * (4 * A * C - B ^ 2) := by ring
      rw [hfac] at h
      have hnn := nonneg_of_mul_nonneg_right h hA_pos
      linarith
  exact ⟨hA, hC, hdisc, hsum⟩

end MatrixInequality

end ForestStability
