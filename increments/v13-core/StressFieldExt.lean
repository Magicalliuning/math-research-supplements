import Mathlib.Tactic
import StressField

/-!
# Same-Piece Differential Homogenization & Vertex-vs-Piece Certificates (`StressFieldExt.lean`)

Completes the full polynomial-piece certificate engine from `verify13/two_stress_field_spec.md`:
1. **`disjoint_vertex_piece_homog`** & **`disjoint_vertex_piece_cert_sound`**:
   Exact degree-`(a + 1)` barycentric homogenization for a contour vertex `p₀ ∈ ℝ²`
   with auxiliary vector `u₀ ∈ ℝ²` against a triangle `A = conv(a₀, a₁, a₂)` with
   degree-`a` tensor field `U` (`a = deg + 2 ≥ 2`).
2. **`diff_barycentric_homog_Q`** & **`diff_barycentric_homog_B`**:
   Exact degree-`(deg + 2)` barycentric homogenization of the same-piece differential
   quadratic form `Q_p(v)` and symmetric bilinear form `B_p(v, w)` for ANY symmetric
   tensor field `U` of degree `deg + 1 ≥ 1` (covering cubic `a = 3` and quartic `a = 4`
   fields required along boundary edges in `TWO.md` §5!).
3. **`same_piece_tensor_nonneg_of_homog`**:
   End-to-end same-piece soundness: if the multiset-grouped homogeneous coefficients of
   `Q_p(d_s)` and `B_p(d_s, d_{s+1})` on a ray cover of the half-plane are all `≥ 0`,
   then `S(triPt a lam, triPt a μ) ≥ 0` for **ALL** `lam, μ` in the standard 2-simplex
   (and hence for arbitrarily many extra vertices lying in piece `A`!).
4. **`cone_cover_of_sorted_upper_half`**:
   Verifies explicitly that any finite sequence of rays `d : Fin (m + 1) → R2` in the
   upper half-plane with `d 0` along `+e₁`, `d m = -d 0`, and `det2 (d s) (d (s+1)) > 0`
   covers ALL of `ℝ²` up to sign `±v`!
-/

noncomputable section
namespace Lean13.StressFieldExt

open Real Set MeasureTheory intervalIntegral
open scoped BigOperators
open Lean13.StressField

/-! ### 0. Shared Helper -/

lemma sum_pow_eq_one (w : Fin 3 → ℝ) (k : ℕ) (hw : ∑ i : Fin 3, w i = 1) :
    ∑ I : Fin k → Fin 3, ∏ t : Fin k, w (I t) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let e : ((Fin k → Fin 3) × Fin 3) ≃ (Fin (k + 1) → Fin 3) :=
      { toFun := fun p => Fin.snoc (α := fun _ => Fin 3) p.1 p.2
        invFun := fun f => (fun t => f t.castSucc, f (Fin.last k))
        left_inv := fun ⟨g, j⟩ => by ext <;> simp [Fin.snoc_castSucc, Fin.snoc_last]
        right_inv := fun f => by
          funext i; refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc_last, Fin.snoc_castSucc] }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hrew : ∀ (g : Fin k → Fin 3) (j : Fin 3),
        ∏ t : Fin (k + 1), w (e (g, j) t) = (∏ t : Fin k, w (g t)) * w j := by
      intro g j
      change ∏ t : Fin (k + 1), w (Fin.snoc (α := fun _ => Fin 3) g j t) = _
      rw [Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
    simp_rw [hrew, ← Finset.mul_sum, hw, mul_one, ih]

lemma linear_map_triPt (a : Fin 3 → R2) (w : Fin 3 → ℝ) (x : R2 → ℝ)
    (hxlin : ∀ α β p q, x (α • p + β • q) = α * x p + β * x q) :
    x (triPt a w) = ∑ i : Fin 3, w i * x (a i) := by
  have hx0 : x 0 = 0 := by have := hxlin 0 0 0 0; simpa using this
  have hstep : ∀ s : Finset (Fin 3), x (∑ i ∈ s, w i • a i) = ∑ i ∈ s, w i * x (a i) := by
    intro s; induction s using Finset.cons_induction with
    | empty => simp [hx0]
    | cons j s hj ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      have h1 := hxlin 1 1 (w j • a j) (∑ i ∈ s, w i • a i)
      simp only [one_smul, one_mul] at h1
      rw [h1, ih]
      have h2 := hxlin (w j) 0 (a j) 0
      simp only [zero_smul, add_zero, zero_mul] at h2
      rw [h2]
  exact hstep Finset.univ

private def snocEquiv (k : ℕ) : ((Fin k → Fin 3) × Fin 3) ≃ (Fin (k + 1) → Fin 3) :=
  { toFun := fun p => Fin.snoc (α := fun _ => Fin 3) p.1 p.2
    invFun := fun f => (fun t => f t.castSucc, f (Fin.last k))
    left_inv := fun ⟨g, j⟩ => by ext <;> simp [Fin.snoc_castSucc, Fin.snoc_last]
    right_inv := fun f => by
      funext i; refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc_last, Fin.snoc_castSucc] }

private def split3Equiv (deg : ℕ) :
    (Fin 3 × Fin 3 × Fin 3 × (Fin deg → Fin 3)) ≃ (Fin (deg + 3) → Fin 3) :=
  { toFun := fun ⟨i0, i1, ilast, rest⟩ t =>
      if h0 : t.val = 0 then i0
      else if h1 : t.val = 1 then i1
      else if hl : t.val = deg + 2 then ilast
      else rest ⟨t.val - 2, by have := t.isLt; omega⟩
    invFun := fun f =>
      (f 0, f 1, f (Fin.last (deg + 2)), fun s => f ⟨s.val + 2, by have := s.isLt; omega⟩)
    left_inv := fun ⟨i0, i1, ilast, rest⟩ => by
      refine Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext ?_ ?_))
      · simp [Fin.last, show deg + 2 ≠ 1 by omega]
      · funext s
        have hs : s.val < deg := s.isLt
        simp only [show s.val + 2 ≠ 0 by omega, show s.val + 2 ≠ 1 by omega,
          show s.val + 2 ≠ deg + 2 by omega, ↓reduceDIte]
        rfl
    right_inv := fun f => by
      funext t
      have htlt : t.val < deg + 3 := t.isLt
      dsimp only
      split_ifs with h0 h1 hl
      · congr 1; exact Fin.ext h0.symm
      · congr 1; exact Fin.ext h1.symm
      · congr 1; exact Fin.ext (by change deg + 2 = t.val; omega)
      · congr 1; exact Fin.ext (by change t.val - 2 + 2 = t.val; omega) }

private lemma prod_split3 (deg : ℕ) (w : Fin 3 → ℝ) (i0 i1 ilast : Fin 3) (rest : Fin deg → Fin 3) :
    ∏ t : Fin (deg + 3), w (split3Equiv deg (i0, i1, ilast, rest) t) =
      w i0 * w i1 * w ilast * ∏ s : Fin deg, w (rest s) := by
  let f : Fin (deg + 3) → ℝ := fun t => w (split3Equiv deg (i0, i1, ilast, rest) t)
  have h0 : (0 : Fin (deg + 3)) ∈ Finset.univ := Finset.mem_univ _
  have h1 : (1 : Fin (deg + 3)) ∈ Finset.univ.erase 0 := by simp
  have hl : Fin.last (deg + 2) ∈ (Finset.univ.erase (0 : Fin (deg + 3))).erase 1 := by
    simp [Fin.ext_iff, Fin.last]
  rw [show (∏ t, f t) = f 0 * ∏ t ∈ Finset.univ.erase 0, f t from (Finset.mul_prod_erase _ f h0).symm,
    show (∏ t ∈ Finset.univ.erase 0, f t) = f 1 * ∏ t ∈ (Finset.univ.erase 0).erase 1, f t from
      (Finset.mul_prod_erase _ f h1).symm,
    show (∏ t ∈ (Finset.univ.erase 0).erase 1, f t) =
      f (Fin.last (deg + 2)) * ∏ t ∈ ((Finset.univ.erase 0).erase 1).erase (Fin.last (deg + 2)), f t from
      (Finset.mul_prod_erase _ f hl).symm]
  have hf0 : f 0 = w i0 := by simp [f, split3Equiv]
  have hf1 : f 1 = w i1 := by simp [f, split3Equiv]
  have hfl : f (Fin.last (deg + 2)) = w ilast := by
    simp [f, split3Equiv, Fin.last, show deg + 2 ≠ 1 by omega]
  have hrest : ∏ t ∈ ((Finset.univ.erase (0 : Fin (deg + 3))).erase 1).erase (Fin.last (deg + 2)), f t =
      ∏ s : Fin deg, w (rest s) := by
    symm
    apply Finset.prod_bij (fun s _ => (⟨s.val + 2, by have := s.isLt; omega⟩ : Fin (deg + 3)))
    · intro s _
      have hs : s.val < deg := s.isLt
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩⟩
      · intro h; have hv := congrArg Fin.val h; change s.val + 2 = deg + 2 at hv; omega
      · intro h; have hv := congrArg Fin.val h; change s.val + 2 = 1 at hv; omega
      · intro h; have hv := congrArg Fin.val h; change s.val + 2 = 0 at hv; omega
    · intro s₁ _ s₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · intro t ht
      have htl : t ≠ Fin.last (deg + 2) := (Finset.mem_erase.mp ht).1
      have ht1 : t ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
      have ht0 : t ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2).1
      have hvl : t.val ≠ deg + 2 := fun h => htl (Fin.ext h)
      have hv1 : t.val ≠ 1 := fun h => ht1 (Fin.ext h)
      have hv0 : t.val ≠ 0 := fun h => ht0 (Fin.ext h)
      have hlt : t.val < deg + 3 := t.isLt
      refine ⟨⟨t.val - 2, by omega⟩, Finset.mem_univ _, Fin.ext (by change t.val - 2 + 2 = t.val; omega)⟩
    · intro s _
      have hs : s.val < deg := s.isLt
      dsimp only [f, split3Equiv]
      simp [show s.val + 2 ≠ 1 by omega, show s.val ≠ deg by omega]
  rw [hf0, hf1, hfl, hrest]; ring

/-! ### 1. Disjoint Contour-Vertex vs Triangle-Piece Barycentric Homogenization -/

/-- Exact degree-`(deg + 3)` barycentric homogenization for a fixed contour vertex `(p₀, u₀)`
against a triangle `A = conv(a₀, a₁, a₂)` with tensor field `U` of degree `deg + 2 ≥ 2`. -/
theorem disjoint_vertex_piece_homog (deg : ℕ) (a : Fin 3 → R2)
    (U : (Fin (deg + 2) → Fin 3) → R2) (p₀ u₀ : R2) (x : R2 → ℝ)
    (hxlin : ∀ α β p q, x (α • p + β • q) = α * x p + β * x q)
    (b : ℝ) (lam : Fin 3 → ℝ) (hlam1 : ∑ i : Fin 3, lam i = 1) :
    let q := triPt a lam
    let uq := tensorField (deg + 2) U lam
    dot2 (uq - u₀) (q - p₀) - (x q + x p₀ - 4 * b) * det2 q p₀ ^ 2 =
      ∑ I : Fin (deg + 3) → Fin 3, (∏ t : Fin (deg + 3), lam (I t)) *
        (dot2 (U (fun t => I t.castSucc) - u₀) (a (I (Fin.last (deg + 2))) - p₀) -
         (x (a (I (Fin.last (deg + 2)))) + x p₀ - 4 * b) *
           det2 (a (I 0)) p₀ * det2 (a (I 1)) p₀) := by
  dsimp only
  have h1 : ∑ I : Fin (deg + 3) → Fin 3, (∏ t, lam (I t)) *
        dot2 (U (fun t => I t.castSucc) - u₀) (a (I (Fin.last (deg + 2))) - p₀) =
      dot2 (tensorField (deg + 2) U lam - u₀) (triPt a lam - p₀) := by
    rw [← Equiv.sum_comp (snocEquiv (deg + 2)), Fintype.sum_prod_type]
    have hrew : ∀ (I' : Fin (deg + 2) → Fin 3) (i : Fin 3),
        (∏ t : Fin (deg + 3), lam (snocEquiv (deg + 2) (I', i) t)) *
          dot2 (U (fun t => snocEquiv (deg + 2) (I', i) t.castSucc) - u₀)
               (a (snocEquiv (deg + 2) (I', i) (Fin.last (deg + 2))) - p₀) =
        ((∏ t : Fin (deg + 2), lam (I' t)) * lam i) * dot2 (U I' - u₀) (a i - p₀) := by
      intro I' i; dsimp [snocEquiv]
      rw [Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
    simp_rw [hrew]
    have hL := sum_pow_eq_one lam (deg + 2) hlam1
    unfold dot2 tensorField triPt
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_sum, Prod.snd_sum,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have hsp : ∀ (I' : Fin (deg + 2) → Fin 3) (i : Fin 3),
        ((∏ t, lam (I' t)) * lam i) *
          (((U I').1 - u₀.1) * ((a i).1 - p₀.1) + ((U I').2 - u₀.2) * ((a i).2 - p₀.2)) =
        ((∏ t, lam (I' t)) * ((U I').1 - u₀.1)) * (lam i * ((a i).1 - p₀.1)) +
        ((∏ t, lam (I' t)) * ((U I').2 - u₀.2)) * (lam i * ((a i).2 - p₀.2)) := fun _ _ => by ring
    simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have hA1 : ∑ i : Fin 3, lam i * ((a i).1 - p₀.1) = (∑ i, lam i * (a i).1) - p₀.1 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hlam1, one_mul]
    have hA2 : ∑ i : Fin 3, lam i * ((a i).2 - p₀.2) = (∑ i, lam i * (a i).2) - p₀.2 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hlam1, one_mul]
    have hU1 : ∑ I' : Fin (deg + 2) → Fin 3, (∏ t, lam (I' t)) * ((U I').1 - u₀.1) =
        (∑ I', (∏ t, lam (I' t)) * (U I').1) - u₀.1 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hL, one_mul]
    have hU2 : ∑ I' : Fin (deg + 2) → Fin 3, (∏ t, lam (I' t)) * ((U I').2 - u₀.2) =
        (∑ I', (∏ t, lam (I' t)) * (U I').2) - u₀.2 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hL, one_mul]
    rw [hA1, hA2, hU1, hU2]
  have h2 : ∑ I : Fin (deg + 3) → Fin 3, (∏ t, lam (I t)) *
        ((x (a (I (Fin.last (deg + 2)))) + x p₀ - 4 * b) *
          det2 (a (I 0)) p₀ * det2 (a (I 1)) p₀) =
      (x (triPt a lam) + x p₀ - 4 * b) * det2 (triPt a lam) p₀ ^ 2 := by
    rw [← Equiv.sum_comp (split3Equiv deg), Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, prod_split3]
    have h0 : ∀ i0 i1 ilast rest, split3Equiv deg (i0, i1, ilast, rest) 0 = i0 := fun _ _ _ _ => by simp [split3Equiv]
    have h1' : ∀ i0 i1 ilast rest, split3Equiv deg (i0, i1, ilast, rest) 1 = i1 := fun _ _ _ _ => by simp [split3Equiv]
    have hl : ∀ i0 i1 ilast rest, split3Equiv deg (i0, i1, ilast, rest) (Fin.last (deg + 2)) = ilast :=
      fun _ _ _ _ => by simp [split3Equiv, Fin.last, show deg + 2 ≠ 1 by omega]
    simp_rw [h0, h1', hl]
    have hLdeg := sum_pow_eq_one lam deg hlam1
    have hpull : ∀ i0 i1 ilast,
        ∑ rest : Fin deg → Fin 3,
          lam i0 * lam i1 * lam ilast * (∏ s, lam (rest s)) *
            ((x (a ilast) + x p₀ - 4 * b) * det2 (a i0) p₀ * det2 (a i1) p₀) =
        (lam i0 * det2 (a i0) p₀) * (lam i1 * det2 (a i1) p₀) *
          (lam ilast * (x (a ilast) + x p₀ - 4 * b)) := by
      intro i0 i1 ilast
      have : ∀ rest : Fin deg → Fin 3,
          lam i0 * lam i1 * lam ilast * (∏ s, lam (rest s)) *
            ((x (a ilast) + x p₀ - 4 * b) * det2 (a i0) p₀ * det2 (a i1) p₀) =
          (∏ s, lam (rest s)) *
            ((lam i0 * det2 (a i0) p₀) * (lam i1 * det2 (a i1) p₀) *
              (lam ilast * (x (a ilast) + x p₀ - 4 * b))) := fun _ => by ring
      simp_rw [this, ← Finset.sum_mul, hLdeg, one_mul]
    simp_rw [hpull]
    have hdet : det2 (triPt a lam) p₀ = ∑ i : Fin 3, lam i * det2 (a i) p₀ := by
      unfold det2 triPt
      simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hx : x (triPt a lam) + x p₀ - 4 * b = ∑ i : Fin 3, lam i * (x (a i) + x p₀ - 4 * b) := by
      rw [linear_map_triPt a lam x hxlin]
      have : ∀ i : Fin 3, lam i * (x (a i) + x p₀ - 4 * b) =
          lam i * x (a i) + lam i * (x p₀ - 4 * b) := fun _ => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.sum_mul, hlam1, one_mul]; ring
    rw [hx, hdet, sq]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i0 _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ilast _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i0 _ => Finset.sum_congr rfl fun i1 _ => by ring
  rw [← h1, ← h2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun I _ => by ring

/-- Multiset-grouped positivity for contour vertex `(p₀, u₀)` vs triangle `A`. -/
theorem disjoint_vertex_piece_cert_sound {α : Type*} [DecidableEq α]
    (deg : ℕ) (a : Fin 3 → R2) (U : (Fin (deg + 2) → Fin 3) → R2)
    (p₀ u₀ : R2) (x : R2 → ℝ) (hxlin : ∀ α₁ β₁ p q, x (α₁ • p + β₁ • q) = α₁ * x p + β₁ * x q)
    (b : ℝ) (clsA : (Fin (deg + 3) → Fin 3) → α)
    (hprodA : ∀ (lam : Fin 3 → ℝ) (I₁ I₂), clsA I₁ = clsA I₂ → ∏ t, lam (I₁ t) = ∏ t, lam (I₂ t))
    (hcoeff : ∀ cA ∈ Finset.univ.image clsA,
      0 ≤ ∑ I ∈ Finset.univ.filter (fun I => clsA I = cA),
        (dot2 (U (fun t => I t.castSucc) - u₀) (a (I (Fin.last (deg + 2))) - p₀) -
         (x (a (I (Fin.last (deg + 2)))) + x p₀ - 4 * b) *
           det2 (a (I 0)) p₀ * det2 (a (I 1)) p₀))
    (lam : Fin 3 → ℝ) (hlam0 : ∀ i, 0 ≤ lam i) (hlam1 : ∑ i, lam i = 1) :
    0 ≤ dot2 (tensorField (deg + 2) U lam - u₀) (triPt a lam - p₀) -
        (x (triPt a lam) + x p₀ - 4 * b) * det2 (triPt a lam) p₀ ^ 2 := by
  rw [disjoint_vertex_piece_homog deg a U p₀ u₀ x hxlin b lam hlam1]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image clsA)
    (g := clsA) (fun I _ => Finset.mem_image_of_mem clsA (Finset.mem_univ I))]
  refine Finset.sum_nonneg fun cA hcA => ?_
  obtain ⟨I₀, _, hI₀⟩ := Finset.mem_image.mp hcA
  rw [Finset.sum_congr rfl fun I hI => by
    rw [hprodA lam I I₀ ((Finset.mem_filter.mp hI).2.trans hI₀.symm)], ← Finset.mul_sum]
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => hlam0 _) (hcoeff cA hcA)

/-! ### 2. Same-Piece Differential Homogenization (`Q_p(v)` and `B_p(v, w)`) -/

/-- Directional derivative of `tensorField` in barycentric direction `d` evaluated in ℝ²
for a symmetric tensor `U` of degree `deg + 1`. -/
def symTensorDeriv (deg : ℕ) (U : (Fin (deg + 1) → Fin 3) → R2) (lam d : Fin 3 → ℝ) : R2 :=
  ((deg + 1 : ℕ) : ℝ) • ∑ idx : Fin deg → Fin 3, ∑ j : Fin 3,
    ((∏ t : Fin deg, lam (idx t)) * d j) • U (Fin.snoc (α := fun _ => Fin 3) idx j)

/-- Exact degree-`(deg + 3)` barycentric homogenization of the symmetric bilinear form
`B_p(v, w)` (`v = triPt a d₁`, `w = triPt a d₂`, `∑ d₁ = ∑ d₂ = 0`) for a symmetric
tensor field `U` of degree `deg + 1` (so `a = 3` gives `deg = 2`, degree-`5` homogeneous
form in `lam`, and `a = 4` gives `deg = 3`, degree-`6`!). -/
theorem diff_barycentric_homog_B (deg : ℕ) (a : Fin 3 → R2)
    (U : (Fin (deg + 1) → Fin 3) → R2) (x : R2 → ℝ)
    (hxlin : ∀ α β p q, x (α • p + β • q) = α * x p + β * x q)
    (b : ℝ) (lam d₁ d₂ : Fin 3 → ℝ) (hlam1 : ∑ i : Fin 3, lam i = 1) :
    let v := triPt a d₁
    let w := triPt a d₂
    let p := triPt a lam
    let Du := symTensorDeriv deg U lam
    (1 / 2 : ℝ) * (dot2 v (Du d₂) + dot2 w (Du d₁)) -
      (2 * x p - 4 * b) * det2 p v * det2 p w =
    ∑ I : Fin (deg + 3) → Fin 3, (∏ t : Fin (deg + 3), lam (I t)) *
      (((deg + 1 : ℕ) : ℝ) / 2 *
        (dot2 v (∑ j : Fin 3, d₂ j • U (Fin.snoc (α := fun _ => Fin 3) (fun s : Fin deg => I ⟨s.val + 2, by omega⟩) j)) +
         dot2 w (∑ j : Fin 3, d₁ j • U (Fin.snoc (α := fun _ => Fin 3) (fun s : Fin deg => I ⟨s.val + 2, by omega⟩) j))) -
       (2 * x (a (I (Fin.last (deg + 2)))) - 4 * b) *
         det2 (a (I 0)) v * det2 (a (I 1)) w) := by
  dsimp only
  have h1 : ∀ (u d : Fin 3 → ℝ) (vec : R2),
      ∑ I : Fin (deg + 3) → Fin 3, (∏ t, lam (I t)) *
        dot2 vec (∑ j : Fin 3, d j • U (Fin.snoc (α := fun _ => Fin 3) (fun s : Fin deg => I ⟨s.val + 2, by omega⟩) j)) =
      dot2 vec (∑ idx : Fin deg → Fin 3, ∑ j : Fin 3,
        ((∏ t : Fin deg, lam (idx t)) * d j) • U (Fin.snoc (α := fun _ => Fin 3) idx j)) := by
    intro _ d vec
    rw [← Equiv.sum_comp (split3Equiv deg), Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, prod_split3]
    have hrest : ∀ i0 i1 ilast rest,
        (fun s : Fin deg => split3Equiv deg (i0, i1, ilast, rest) ⟨s.val + 2, by have := s.isLt; omega⟩) = rest := by
      intro i0 i1 ilast rest; funext s
      have hs : s.val < deg := s.isLt
      simp [split3Equiv, show s.val + 2 ≠ 1 by omega, show s.val ≠ deg by omega]
    simp_rw [hrest]
    have hpull : ∀ i0 i1 ilast,
        ∑ rest : Fin deg → Fin 3,
          lam i0 * lam i1 * lam ilast * (∏ s, lam (rest s)) *
            dot2 vec (∑ j : Fin 3, d j • U (Fin.snoc (α := fun _ => Fin 3) rest j)) =
        lam i0 * (lam i1 * (lam ilast *
          ∑ rest : Fin deg → Fin 3, (∏ s, lam (rest s)) *
            dot2 vec (∑ j : Fin 3, d j • U (Fin.snoc (α := fun _ => Fin 3) rest j)))) := by
      intro i0 i1 ilast; simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [hpull]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, hlam1, one_mul]
    unfold dot2
    simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun idx _ => ?_
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ I : Fin (deg + 3) → Fin 3, (∏ t, lam (I t)) *
        ((2 * x (a (I (Fin.last (deg + 2)))) - 4 * b) *
          det2 (a (I 0)) (triPt a d₁) * det2 (a (I 1)) (triPt a d₂)) =
      (2 * x (triPt a lam) - 4 * b) *
        det2 (triPt a lam) (triPt a d₁) * det2 (triPt a lam) (triPt a d₂) := by
    rw [← Equiv.sum_comp (split3Equiv deg), Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, prod_split3]
    have h0 : ∀ i0 i1 ilast rest, split3Equiv deg (i0, i1, ilast, rest) 0 = i0 := fun _ _ _ _ => by simp [split3Equiv]
    have h1' : ∀ i0 i1 ilast rest, split3Equiv deg (i0, i1, ilast, rest) 1 = i1 := fun _ _ _ _ => by simp [split3Equiv]
    have hl : ∀ i0 i1 ilast rest, split3Equiv deg (i0, i1, ilast, rest) (Fin.last (deg + 2)) = ilast :=
      fun _ _ _ _ => by simp [split3Equiv, Fin.last, show deg + 2 ≠ 1 by omega]
    simp_rw [h0, h1', hl]
    have hLdeg := sum_pow_eq_one lam deg hlam1
    have hpull : ∀ i0 i1 ilast,
        ∑ rest : Fin deg → Fin 3,
          lam i0 * lam i1 * lam ilast * (∏ s, lam (rest s)) *
            ((2 * x (a ilast) - 4 * b) * det2 (a i0) (triPt a d₁) * det2 (a i1) (triPt a d₂)) =
        (lam i0 * det2 (a i0) (triPt a d₁)) * (lam i1 * det2 (a i1) (triPt a d₂)) *
          (lam ilast * (2 * x (a ilast) - 4 * b)) := by
      intro i0 i1 ilast
      have : ∀ rest : Fin deg → Fin 3,
          lam i0 * lam i1 * lam ilast * (∏ s, lam (rest s)) *
            ((2 * x (a ilast) - 4 * b) * det2 (a i0) (triPt a d₁) * det2 (a i1) (triPt a d₂)) =
          (∏ s, lam (rest s)) *
            ((lam i0 * det2 (a i0) (triPt a d₁)) * (lam i1 * det2 (a i1) (triPt a d₂)) *
              (lam ilast * (2 * x (a ilast) - 4 * b))) := fun _ => by ring
      simp_rw [this, ← Finset.sum_mul, hLdeg, one_mul]
    simp_rw [hpull]
    have hdet : ∀ v : R2, det2 (triPt a lam) v = ∑ i : Fin 3, lam i * det2 (a i) v := by
      intro v; unfold det2 triPt
      simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hx : 2 * x (triPt a lam) - 4 * b = ∑ i : Fin 3, lam i * (2 * x (a i) - 4 * b) := by
      rw [linear_map_triPt a lam x hxlin]
      have : ∀ i : Fin 3, lam i * (2 * x (a i) - 4 * b) =
          2 * (lam i * x (a i)) - 4 * b * lam i := fun _ => by ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hlam1, mul_one]
    rw [hx, hdet (triPt a d₁), hdet (triPt a d₂)]
    simp only [Finset.sum_mul, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i1 _ =>
      Finset.sum_congr rfl fun i0 _ => Finset.sum_congr rfl fun ilast _ => by ring
  have hsmul : ∀ (c : ℝ) (v w : R2), dot2 v (c • w) = c * dot2 v w := by
    intro c v w; unfold dot2; dsimp; ring
  have hsum_eq :
      ∑ I : Fin (deg + 3) → Fin 3, (∏ t, lam (I t)) *
        (((deg + 1 : ℕ) : ℝ) / 2 *
          (dot2 (triPt a d₁) (∑ j, d₂ j • U (Fin.snoc (α := fun _ => Fin 3) (fun s => I ⟨s.val + 2, by omega⟩) j)) +
           dot2 (triPt a d₂) (∑ j, d₁ j • U (Fin.snoc (α := fun _ => Fin 3) (fun s => I ⟨s.val + 2, by omega⟩) j))) -
         (2 * x (a (I (Fin.last (deg + 2)))) - 4 * b) *
           det2 (a (I 0)) (triPt a d₁) * det2 (a (I 1)) (triPt a d₂)) =
      ((deg + 1 : ℕ) : ℝ) / 2 *
        ((∑ I : Fin (deg + 3) → Fin 3, (∏ t, lam (I t)) *
            dot2 (triPt a d₁) (∑ j, d₂ j • U (Fin.snoc (α := fun _ => Fin 3) (fun s => I ⟨s.val + 2, by omega⟩) j))) +
         (∑ I : Fin (deg + 3) → Fin 3, (∏ t, lam (I t)) *
            dot2 (triPt a d₂) (∑ j, d₁ j • U (Fin.snoc (α := fun _ => Fin 3) (fun s => I ⟨s.val + 2, by omega⟩) j)))) -
      (∑ I : Fin (deg + 3) → Fin 3, (∏ t, lam (I t)) *
        ((2 * x (a (I (Fin.last (deg + 2)))) - 4 * b) *
          det2 (a (I 0)) (triPt a d₁) * det2 (a (I 1)) (triPt a d₂))) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun I _ => by ring
  rw [hsum_eq, h1 d₂ d₂ (triPt a d₁), h1 d₁ d₁ (triPt a d₂), h2]
  unfold symTensorDeriv; rw [hsmul, hsmul]; ring

/-- Diagonal specialization: exact degree-`(deg + 3)` homogenization of `Q_p(v)`! -/
theorem diff_barycentric_homog_Q (deg : ℕ) (a : Fin 3 → R2)
    (U : (Fin (deg + 1) → Fin 3) → R2) (x : R2 → ℝ)
    (hxlin : ∀ α β p q, x (α • p + β • q) = α * x p + β * x q)
    (b : ℝ) (lam d : Fin 3 → ℝ) (hlam1 : ∑ i : Fin 3, lam i = 1) :
    let v := triPt a d
    let p := triPt a lam
    dot2 v (symTensorDeriv deg U lam d) - (2 * x p - 4 * b) * det2 p v ^ 2 =
    ∑ I : Fin (deg + 3) → Fin 3, (∏ t : Fin (deg + 3), lam (I t)) *
      (((deg + 1 : ℕ) : ℝ) *
        dot2 v (∑ j : Fin 3, d j • U (Fin.snoc (α := fun _ => Fin 3) (fun s : Fin deg => I ⟨s.val + 2, by omega⟩) j)) -
       (2 * x (a (I (Fin.last (deg + 2)))) - 4 * b) *
         det2 (a (I 0)) v * det2 (a (I 1)) v) := by
  have h := diff_barycentric_homog_B deg a U x hxlin b lam d d hlam1
  dsimp only at h ⊢
  convert h using 1
  · ring
  · exact Finset.sum_congr rfl fun I _ => by ring

/-- **Ray-Cover Lemma for Upper-Half-Plane Sorted Rays**:
If `d : Fin (m + 1) → R2` satisfies `d m = -d 0`, `det2 (d 0) (d s) ≥ 0` for all `s`,
and `det2 (d s) (d (s+1)) > 0` for all `s : Fin m`, then every `v ∈ ℝ²` has `v` or `-v`
in the nonnegative span of some adjacent pair `(d s, d (s+1))`! -/
theorem cone_cover_of_sorted_upper_half (m : ℕ) (hm : 0 < m) (d : Fin (m + 1) → R2)
    (hend : d ⟨m, by omega⟩ = -d 0)
    (_hupper : ∀ s : Fin (m + 1), 0 ≤ det2 (d 0) (d s))
    (hpos : ∀ s : Fin m, 0 < det2 (d s.castSucc) (d s.succ)) :
    ∀ v : R2, ∃ s : Fin m, ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧
      (v = α • d s.castSucc + β • d s.succ ∨ -v = α • d s.castSucc + β • d s.succ) := by
  have hfind : ∀ w : R2, 0 ≤ det2 (d 0) w →
      ∃ s : Fin m, ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ w = α • d s.castSucc + β • d s.succ := by
    intro w hw0
    have hstep : ∀ n : ℕ, (hn : n < m) → 0 ≤ det2 (d ⟨n, by omega⟩) w →
        ∃ s : Fin m, ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ w = α • d s.castSucc + β • d s.succ := by
      intro n hn hnn
      induction hd : m - 1 - n generalizing n with
      | zero =>
        have hnm : n + 1 = m := by omega
        have hD : 0 < det2 (d ⟨n, by omega⟩) (d ⟨n + 1, by omega⟩) := hpos ⟨n, hn⟩
        have h2 : 0 ≤ det2 w (d ⟨n + 1, by omega⟩) := by
          have heq : (⟨n + 1, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := Fin.ext hnm
          rw [heq, hend]; unfold det2; dsimp; unfold det2 at hw0; linarith
        refine ⟨⟨n, hn⟩, det2 w (d ⟨n + 1, by omega⟩) / det2 (d ⟨n, by omega⟩) (d ⟨n + 1, by omega⟩),
          det2 (d ⟨n, by omega⟩) w / det2 (d ⟨n, by omega⟩) (d ⟨n + 1, by omega⟩),
          div_nonneg h2 hD.le, div_nonneg hnn hD.le, ?_⟩
        ext
        · change w.1 = _ * (d ⟨n, by omega⟩).1 + _ * (d ⟨n + 1, by omega⟩).1
          field_simp [hD.ne']; unfold det2; ring
        · change w.2 = _ * (d ⟨n, by omega⟩).2 + _ * (d ⟨n + 1, by omega⟩).2
          field_simp [hD.ne']; unfold det2; ring
      | succ k ih =>
        by_cases hnext : 0 ≤ det2 (d ⟨n + 1, by omega⟩) w
        · exact ih (n + 1) (by omega) hnext (by omega)
        · have hD : 0 < det2 (d ⟨n, by omega⟩) (d ⟨n + 1, by omega⟩) := hpos ⟨n, hn⟩
          have h2 : 0 ≤ det2 w (d ⟨n + 1, by omega⟩) := by rw [det2_swap]; linarith
          refine ⟨⟨n, hn⟩, det2 w (d ⟨n + 1, by omega⟩) / det2 (d ⟨n, by omega⟩) (d ⟨n + 1, by omega⟩),
            det2 (d ⟨n, by omega⟩) w / det2 (d ⟨n, by omega⟩) (d ⟨n + 1, by omega⟩),
            div_nonneg h2 hD.le, div_nonneg hnn hD.le, ?_⟩
          ext
          · change w.1 = _ * (d ⟨n, by omega⟩).1 + _ * (d ⟨n + 1, by omega⟩).1
            field_simp [hD.ne']; unfold det2; ring
          · change w.2 = _ * (d ⟨n, by omega⟩).2 + _ * (d ⟨n + 1, by omega⟩).2
            field_simp [hD.ne']; unfold det2; ring
    exact hstep 0 hm hw0
  intro v
  by_cases hv : 0 ≤ det2 (d 0) v
  · obtain ⟨s, α, β, hα, hβ, heq⟩ := hfind v hv
    exact ⟨s, α, β, hα, hβ, Or.inl heq⟩
  · have hnv : 0 ≤ det2 (d 0) (-v) := by unfold det2 at hv ⊢; dsimp; linarith
    obtain ⟨s, α, β, hα, hβ, heq⟩ := hfind (-v) hnv
    exact ⟨s, α, β, hα, hβ, Or.inr heq⟩

/-- **End-to-End Same-Piece Symmetric Tensor Certificate Theorem (`TWO.md` §§3 & 5)**:
If a symmetric tensor field `U` of degree `deg + 1` on triangle `A = conv(a₀, a₁, a₂)`
has nonnegative multiset-grouped homogeneous coefficients for `Q_p(d_s)` and `B_p(d_s, d_{s+1})`
on a sorted upper-half-plane ray cover `d : Fin (m + 1) → R2` (with `d_s = triPt a δ_s`,
`∑ δ_s = 0`), then `stressMargin u (dot2 ndir) b (triPt a lam) (triPt a μ) ≥ 0`
for **ALL** `lam, μ` in the standard 2-simplex (and therefore for ANY number of extra
vertices landing in piece `A`!). -/
theorem same_piece_tensor_nonneg_of_homog {α : Type*} [DecidableEq α]
    (deg m : ℕ) (hm : 0 < m) (a : Fin 3 → R2)
    (hnondeg : det2 (a 1 - a 0) (a 2 - a 0) ≠ 0)
    (U : (Fin (deg + 1) → Fin 3) → R2)
    (hUsymm : ∀ idx : Fin (deg + 1) → Fin 3, ∀ σ : Equiv.Perm (Fin (deg + 1)), U (idx ∘ σ) = U idx)
    (ndir : R2) (b : ℝ)
    (δ : Fin (m + 1) → (Fin 3 → ℝ))
    (hδsum : ∀ s : Fin (m + 1), ∑ i : Fin 3, δ s i = 0)
    (hend : triPt a (δ ⟨m, by omega⟩) = -triPt a (δ 0))
    (hupper : ∀ s : Fin (m + 1), 0 ≤ det2 (triPt a (δ 0)) (triPt a (δ s)))
    (hpos : ∀ s : Fin m, 0 < det2 (triPt a (δ s.castSucc)) (triPt a (δ s.succ)))
    (cls : (Fin (deg + 3) → Fin 3) → α)
    (hprod : ∀ (lam : Fin 3 → ℝ) (I₁ I₂), cls I₁ = cls I₂ → ∏ t, lam (I₁ t) = ∏ t, lam (I₂ t))
    (hcoeffQ : ∀ s : Fin (m + 1), ∀ c ∈ Finset.univ.image cls,
      0 ≤ ∑ I ∈ Finset.univ.filter (fun I => cls I = c),
        (((deg + 1 : ℕ) : ℝ) *
          dot2 (triPt a (δ s)) (∑ j, δ s j • U (Fin.snoc (α := fun _ => Fin 3) (fun t : Fin deg => I ⟨t.val + 2, by omega⟩) j)) -
         (2 * dot2 ndir (a (I (Fin.last (deg + 2)))) - 4 * b) *
           det2 (a (I 0)) (triPt a (δ s)) * det2 (a (I 1)) (triPt a (δ s))))
    (hcoeffB : ∀ s : Fin m, ∀ c ∈ Finset.univ.image cls,
      0 ≤ ∑ I ∈ Finset.univ.filter (fun I => cls I = c),
        (((deg + 1 : ℕ) : ℝ) / 2 *
          (dot2 (triPt a (δ s.castSucc)) (∑ j, δ s.succ j • U (Fin.snoc (α := fun _ => Fin 3) (fun t : Fin deg => I ⟨t.val + 2, by omega⟩) j)) +
           dot2 (triPt a (δ s.succ)) (∑ j, δ s.castSucc j • U (Fin.snoc (α := fun _ => Fin 3) (fun t : Fin deg => I ⟨t.val + 2, by omega⟩) j))) -
         (2 * dot2 ndir (a (I (Fin.last (deg + 2)))) - 4 * b) *
           det2 (a (I 0)) (triPt a (δ s.castSucc)) * det2 (a (I 1)) (triPt a (δ s.succ))))
    (lam μ : Fin 3 → ℝ)
    (hlam0 : ∀ i, 0 ≤ lam i) (hlam1 : ∑ i, lam i = 1)
    (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1) :
    0 ≤ dot2 (tensorField (deg + 1) U lam - tensorField (deg + 1) U μ)
             (triPt a lam - triPt a μ) -
        (dot2 ndir (triPt a lam) + dot2 ndir (triPt a μ) - 4 * b) *
          det2 (triPt a lam) (triPt a μ) ^ 2 := by
  let dvec : Fin 3 → ℝ := fun i => lam i - μ i
  let v : R2 := triPt a dvec
  have hsum_d : ∑ i : Fin 3, dvec i = 0 := by
    dsimp [dvec]; rw [Finset.sum_sub_distrib, hlam1, hμ1, sub_self]
  have hv_eq : v = triPt a lam - triPt a μ := by
    dsimp [v, dvec]; unfold triPt
    ext <;> (simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_sub, Prod.snd_sub, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring)
  -- Uniqueness of zero-sum barycentric representation on a nondegenerate triangle
  have huniq : ∀ (e₁ e₂ : Fin 3 → ℝ), (∑ i, e₁ i = 0) → (∑ i, e₂ i = 0) →
      triPt a e₁ = triPt a e₂ → e₁ = e₂ := by
    intro e₁ e₂ hs1 hs2 heq
    rw [Fin.sum_univ_three] at hs1 hs2
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    unfold triPt at h1 h2
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, Fin.sum_univ_three] at h1 h2
    have hd1 : (e₁ 1 - e₂ 1) * ((a 1).1 - (a 0).1) + (e₁ 2 - e₂ 2) * ((a 2).1 - (a 0).1) = 0 := by
      linear_combination h1 - (a 0).1 * (hs1 - hs2)
    have hd2 : (e₁ 1 - e₂ 1) * ((a 1).2 - (a 0).2) + (e₁ 2 - e₂ 2) * ((a 2).2 - (a 0).2) = 0 := by
      linear_combination h2 - (a 0).2 * (hs1 - hs2)
    have hdet' : ((a 1).1 - (a 0).1) * ((a 2).2 - (a 0).2) - ((a 1).2 - (a 0).2) * ((a 2).1 - (a 0).1) ≠ 0 := by
      simpa [det2] using hnondeg
    have h1z : e₁ 1 - e₂ 1 = 0 := by
      have hm : (e₁ 1 - e₂ 1) * (((a 1).1 - (a 0).1) * ((a 2).2 - (a 0).2) -
          ((a 1).2 - (a 0).2) * ((a 2).1 - (a 0).1)) = 0 := by
        linear_combination ((a 2).2 - (a 0).2) * hd1 - ((a 2).1 - (a 0).1) * hd2
      exact (mul_eq_zero.mp hm).resolve_right hdet'
    have h2z : e₁ 2 - e₂ 2 = 0 := by
      have hm : (e₁ 2 - e₂ 2) * (((a 1).1 - (a 0).1) * ((a 2).2 - (a 0).2) -
          ((a 1).2 - (a 0).2) * ((a 2).1 - (a 0).1)) = 0 := by
        linear_combination ((a 1).1 - (a 0).1) * hd2 - ((a 1).2 - (a 0).2) * hd1
      exact (mul_eq_zero.mp hm).resolve_right hdet'
    funext i; fin_cases i
    · change e₁ 0 = e₂ 0; linarith
    · change e₁ 1 = e₂ 1; linarith
    · change e₁ 2 = e₂ 2; linarith
  -- Obtain ray-cover representation of `±v`
  have hcov := cone_cover_of_sorted_upper_half m hm (fun s => triPt a (δ s)) hend hupper hpos v
  obtain ⟨s, c₁, c₂, hc₁, hc₂, hv_or⟩ := hcov
  -- Linearity of `symTensorDeriv` in `d`
  have hDu_add : ∀ ρ e₁ e₂, symTensorDeriv deg U ρ (fun i => e₁ i + e₂ i) =
      symTensorDeriv deg U ρ e₁ + symTensorDeriv deg U ρ e₂ := by
    intro ρ e₁ e₂; unfold symTensorDeriv
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun idx _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      ext <;> (simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]; ring)
  have hDu_smul : ∀ ρ (c : ℝ) e, symTensorDeriv deg U ρ (fun i => c * e i) =
      c • symTensorDeriv deg U ρ e := by
    intro ρ c e; unfold symTensorDeriv
    refine Prod.ext ?_ ?_ <;>
      (simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sum, Prod.snd_sum, smul_eq_mul, Finset.mul_sum];
       exact Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun j _ => by ring)
  have htri_lin : ∀ (c₁ c₂ : ℝ) (e₁ e₂ : Fin 3 → ℝ),
      triPt a (fun i => c₁ * e₁ i + c₂ * e₂ i) = c₁ • triPt a e₁ + c₂ • triPt a e₂ := by
    intro c₁ c₂ e₁ e₂; unfold triPt
    refine Prod.ext ?_ ?_ <;>
      (simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
        Prod.snd_add, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib];
       exact Finset.sum_congr rfl fun _ _ => by ring)
  have hxlin : ∀ α₁ β₁ (p q : R2), dot2 ndir (α₁ • p + β₁ • q) = α₁ * dot2 ndir p + β₁ * dot2 ndir q := by
    intro _ _ _ _; unfold dot2; dsimp; ring
  -- Nonnegativity of `Q` and `B` on rays for every `ρ` in the simplex
  have hgrp : ∀ (ρ : Fin 3 → ℝ) (f : (Fin (deg + 3) → Fin 3) → ℝ),
      (∀ i, 0 ≤ ρ i) →
      (∀ c ∈ Finset.univ.image cls, 0 ≤ ∑ I ∈ Finset.univ.filter (fun I => cls I = c), f I) →
      0 ≤ ∑ I : Fin (deg + 3) → Fin 3, (∏ t, ρ (I t)) * f I := by
    intro ρ f hρ0 hcf
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image cls)
      (g := cls) (fun I _ => Finset.mem_image_of_mem cls (Finset.mem_univ I))]
    refine Finset.sum_nonneg fun c hc => ?_
    obtain ⟨I₀, _, hI₀⟩ := Finset.mem_image.mp hc
    rw [Finset.sum_congr rfl fun I hI => by
      rw [hprod ρ I I₀ ((Finset.mem_filter.mp hI).2.trans hI₀.symm)], ← Finset.mul_sum]
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => hρ0 _) (hcf c hc)
  have hQ_pw : ∀ (ρ : Fin 3 → ℝ), (∀ i, 0 ≤ ρ i) → (∑ i, ρ i = 1) →
      0 ≤ dot2 v (symTensorDeriv deg U ρ dvec) -
          (2 * dot2 ndir (triPt a ρ) - 4 * b) * det2 (triPt a ρ) v ^ 2 := by
    intro ρ hρ0 hρ1
    have hQ1 : 0 ≤ dot2 (triPt a (δ s.castSucc)) (symTensorDeriv deg U ρ (δ s.castSucc)) -
        (2 * dot2 ndir (triPt a ρ) - 4 * b) * det2 (triPt a ρ) (triPt a (δ s.castSucc)) ^ 2 := by
      rw [diff_barycentric_homog_Q deg a U (dot2 ndir) hxlin b ρ (δ s.castSucc) hρ1]
      exact hgrp ρ _ hρ0 (hcoeffQ s.castSucc)
    have hQ2 : 0 ≤ dot2 (triPt a (δ s.succ)) (symTensorDeriv deg U ρ (δ s.succ)) -
        (2 * dot2 ndir (triPt a ρ) - 4 * b) * det2 (triPt a ρ) (triPt a (δ s.succ)) ^ 2 := by
      rw [diff_barycentric_homog_Q deg a U (dot2 ndir) hxlin b ρ (δ s.succ) hρ1]
      exact hgrp ρ _ hρ0 (hcoeffQ s.succ)
    have hB12 : 0 ≤ (1 / 2 : ℝ) * (dot2 (triPt a (δ s.castSucc)) (symTensorDeriv deg U ρ (δ s.succ)) +
          dot2 (triPt a (δ s.succ)) (symTensorDeriv deg U ρ (δ s.castSucc))) -
        (2 * dot2 ndir (triPt a ρ) - 4 * b) * det2 (triPt a ρ) (triPt a (δ s.castSucc)) *
          det2 (triPt a ρ) (triPt a (δ s.succ)) := by
      rw [diff_barycentric_homog_B deg a U (dot2 ndir) hxlin b ρ (δ s.castSucc) (δ s.succ) hρ1]
      exact hgrp ρ _ hρ0 (hcoeffB s)
    let comb : Fin 3 → ℝ := fun i => c₁ * δ s.castSucc i + c₂ * δ s.succ i
    have hsum_c : ∑ i : Fin 3, comb i = 0 := by
      dsimp [comb]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hδsum s.castSucc, hδsum s.succ]; ring
    have hQ_comb : 0 ≤ dot2 (triPt a comb) (symTensorDeriv deg U ρ comb) -
        (2 * dot2 ndir (triPt a ρ) - 4 * b) * det2 (triPt a ρ) (triPt a comb) ^ 2 := by
      rw [htri_lin, hDu_add, hDu_smul, hDu_smul]
      have hexp : dot2 (c₁ • triPt a (δ s.castSucc) + c₂ • triPt a (δ s.succ))
              (c₁ • symTensorDeriv deg U ρ (δ s.castSucc) + c₂ • symTensorDeriv deg U ρ (δ s.succ)) -
            (2 * dot2 ndir (triPt a ρ) - 4 * b) *
              det2 (triPt a ρ) (c₁ • triPt a (δ s.castSucc) + c₂ • triPt a (δ s.succ)) ^ 2 =
          c₁ ^ 2 * (dot2 (triPt a (δ s.castSucc)) (symTensorDeriv deg U ρ (δ s.castSucc)) -
            (2 * dot2 ndir (triPt a ρ) - 4 * b) * det2 (triPt a ρ) (triPt a (δ s.castSucc)) ^ 2) +
          2 * c₁ * c₂ * ((1 / 2 : ℝ) * (dot2 (triPt a (δ s.castSucc)) (symTensorDeriv deg U ρ (δ s.succ)) +
              dot2 (triPt a (δ s.succ)) (symTensorDeriv deg U ρ (δ s.castSucc))) -
            (2 * dot2 ndir (triPt a ρ) - 4 * b) * det2 (triPt a ρ) (triPt a (δ s.castSucc)) *
              det2 (triPt a ρ) (triPt a (δ s.succ))) +
          c₂ ^ 2 * (dot2 (triPt a (δ s.succ)) (symTensorDeriv deg U ρ (δ s.succ)) -
            (2 * dot2 ndir (triPt a ρ) - 4 * b) * det2 (triPt a ρ) (triPt a (δ s.succ)) ^ 2) := by
        unfold dot2 det2; dsimp; ring
      rw [hexp]; positivity
    rcases hv_or with hv1 | hnv
    · have hd_eq : dvec = comb := huniq dvec comb hsum_d hsum_c (by change v = triPt a comb; rw [hv1, htri_lin])
      rw [show v = triPt a comb by rw [hv1, htri_lin], hd_eq]; exact hQ_comb
    · have hnd_eq : (fun i => (-1 : ℝ) * dvec i) = comb := huniq _ comb
        (by rw [← Finset.mul_sum, hsum_d, mul_zero]) hsum_c
        (by rw [show triPt a (fun i => (-1 : ℝ) * dvec i) = -v by
              have := htri_lin (-1) 0 dvec 0; simpa [v] using this, hnv, htri_lin])
      have hd_eq : dvec = fun i => (-1 : ℝ) * comb i := by
        funext i; have hi := congrFun hnd_eq i; change (-1 : ℝ) * dvec i = comb i at hi; linarith
      have hv_neg : v = -triPt a comb := by
        rw [← htri_lin] at hnv; rw [← neg_neg v, hnv]
      rw [hv_neg, hd_eq, hDu_smul]
      have hneg : dot2 (-triPt a comb) ((-1 : ℝ) • symTensorDeriv deg U ρ comb) -
          (2 * dot2 ndir (triPt a ρ) - 4 * b) * det2 (triPt a ρ) (-triPt a comb) ^ 2 =
        dot2 (triPt a comb) (symTensorDeriv deg U ρ comb) -
          (2 * dot2 ndir (triPt a ρ) - 4 * b) * det2 (triPt a ρ) (triPt a comb) ^ 2 := by
        unfold dot2 det2; dsimp; ring
      rw [hneg]; exact hQ_comb
  -- Integrate along `t ∈ [0, 1]` using FTC (`tensorField_hasDerivAt` + `tensorDeriv_symm_eq`)!
  let ρ : ℝ → Fin 3 → ℝ := fun t i => μ i + t * dvec i
  have h1 : ∫ t in (0 : ℝ)..1, dot2 v (symTensorDeriv deg U (ρ t) dvec) =
      dot2 (tensorField (deg + 1) U lam - tensorField (deg + 1) U μ) v := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun τ : ℝ => dot2 v (tensorField (deg + 1) U (ρ τ)))
          (dot2 v (symTensorDeriv deg U (ρ t) dvec)) t := by
      intro t _
      have h := tensorField_hasDerivAt (deg + 1) U μ dvec v t
      rwa [tensorDeriv_symm_eq deg U hUsymm (ρ t) dvec] at h
    have hc : Continuous (fun t : ℝ => dot2 v (symTensorDeriv deg U (ρ t) dvec)) := by
      unfold dot2 symTensorDeriv
      simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      fun_prop
    rw [integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)]
    have hρ1 : ρ 1 = lam := by funext i; dsimp [ρ, dvec]; ring
    have hρ0 : ρ 0 = μ := by funext i; dsimp [ρ]; ring
    rw [hρ1, hρ0]; unfold dot2; dsimp; ring
  have h2 : ∫ t in (0 : ℝ)..1, (2 * dot2 ndir (triPt a (ρ t)) - 4 * b) * det2 (triPt a (ρ t)) v ^ 2 =
      (dot2 ndir (triPt a lam) + dot2 ndir (triPt a μ) - 4 * b) * det2 (triPt a lam) (triPt a μ) ^ 2 := by
    have hρt : ∀ t : ℝ, triPt a (ρ t) = triPt a μ + t • v := by
      intro t; dsimp [ρ, v, dvec]; unfold triPt
      refine Prod.ext ?_ ?_ <;>
        (simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
          Prod.snd_add, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib];
         exact Finset.sum_congr rfl fun _ _ => by ring)
    have hdet_c : ∀ t : ℝ, det2 (triPt a (ρ t)) v = -det2 (triPt a lam) (triPt a μ) := by
      intro t; rw [hρt t, hv_eq]; unfold det2; dsimp; ring
    have hfun : (fun t : ℝ => (2 * dot2 ndir (triPt a (ρ t)) - 4 * b) * det2 (triPt a (ρ t)) v ^ 2) =
        fun t : ℝ => (2 * dot2 ndir (triPt a μ) - 4 * b +
          2 * (dot2 ndir (triPt a lam) - dot2 ndir (triPt a μ)) * t) *
          det2 (triPt a lam) (triPt a μ) ^ 2 := by
      funext t; rw [hdet_c t, hρt t, hv_eq]; unfold dot2; dsimp; ring
    rw [hfun, intervalIntegral.integral_mul_const]
    let P : ℝ → ℝ := fun t => (2 * dot2 ndir (triPt a μ) - 4 * b) * t +
      (dot2 ndir (triPt a lam) - dot2 ndir (triPt a μ)) * t ^ 2
    have hP : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt P (2 * dot2 ndir (triPt a μ) - 4 * b +
          2 * (dot2 ndir (triPt a lam) - dot2 ndir (triPt a μ)) * t) t := by
      intro t _
      have ht : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
      have ht2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t :=
        (ht.fun_pow 2).congr_deriv (by ring)
      exact ((ht.const_mul _).add (ht2.const_mul _)).congr_deriv (by ring)
    rw [integral_eq_sub_of_hasDerivAt hP ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
    dsimp [P]; ring
  have hc1 : Continuous (fun t : ℝ => dot2 v (symTensorDeriv deg U (ρ t) dvec)) := by
    unfold dot2 symTensorDeriv
    simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    fun_prop
  have hc2 : Continuous (fun t : ℝ => (2 * dot2 ndir (triPt a (ρ t)) - 4 * b) * det2 (triPt a (ρ t)) v ^ 2) := by
    unfold dot2 det2 triPt
    simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    fun_prop
  rw [← hv_eq, ← h1, ← h2, ← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)]
  refine intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1) fun t ht => ?_
  refine hQ_pw (ρ t) (fun i => ?_) ?_
  · dsimp [ρ, dvec]
    have : (1 - t) * μ i + t * lam i = μ i + t * (lam i - μ i) := by ring
    rw [← this]; exact add_nonneg (mul_nonneg (by linarith [ht.2]) (hμ0 i)) (mul_nonneg ht.1 (hlam0 i))
  · dsimp [ρ]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, hμ1, hsum_d]; ring

end Lean13.StressFieldExt

#print axioms Lean13.StressFieldExt.sum_pow_eq_one
#print axioms Lean13.StressFieldExt.linear_map_triPt
#print axioms Lean13.StressFieldExt.disjoint_vertex_piece_homog
#print axioms Lean13.StressFieldExt.disjoint_vertex_piece_cert_sound
#print axioms Lean13.StressFieldExt.diff_barycentric_homog_B
#print axioms Lean13.StressFieldExt.diff_barycentric_homog_Q
#print axioms Lean13.StressFieldExt.cone_cover_of_sorted_upper_half
#print axioms Lean13.StressFieldExt.same_piece_tensor_nonneg_of_homog
