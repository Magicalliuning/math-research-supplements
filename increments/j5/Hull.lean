import Design
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Normed

/-! Finite mixtures of unit product projectors and separation. -/
noncomputable section
open Matrix Set Module
open scoped ComplexConjugate Matrix.Norms.Elementwise
namespace Qutrit

def combinations (s : Set Op) (m : ℕ) : Set Op :=
  (fun p : (Fin m → ℝ) × (Fin m → Op) => ∑ i, p.1 i • p.2 i) ''
    (stdSimplex ℝ (Fin m) ×ˢ {z | ∀ i, z i ∈ s})

theorem compact_combinations {s : Set Op} (hs : IsCompact s) (m : ℕ) :
    IsCompact (combinations s m) := by
  exact ((isCompact_stdSimplex ℝ (Fin m)).prod
    (isCompact_pi_infinite (s := fun _ : Fin m => s) fun _ => hs)).image (by fun_prop)

theorem hull_eq (s : Set Op) :
    convexHull ℝ s = ⋃ m : Fin (finrank ℝ Op + 2), combinations s m := by
  ext M
  constructor
  · intro h
    obtain ⟨ι, fi, z, w, hz, hi, hp, hw, hm⟩ := eq_pos_convex_span_of_mem_convexHull h
    let _ : Fintype ι := fi
    have hc : Fintype.card ι ≤ finrank ℝ Op + 1 :=
      hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    let e := (Fintype.equivFin ι).symm
    refine mem_iUnion.mpr ⟨⟨Fintype.card ι, Nat.lt_succ_of_le hc⟩, (w ∘ e, z ∘ e), ?_, ?_⟩
    · exact ⟨⟨fun i => (hp (e i)).le, (e.sum_comp w).trans hw⟩,
        fun i => hz (mem_range_self (e i))⟩
    · exact (e.sum_comp fun j => w j • z j).trans hm
  · intro h
    obtain ⟨m, ⟨w,z⟩, ⟨hw,hz⟩, rfl⟩ := mem_iUnion.mp h
    exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw.1 i) hw.2
      fun i _ => subset_convexHull ℝ s (hz i)

def weight (a : LocalVec) : ℝ := ∑ i, ‖a i‖^2

def sphere3 : Set LocalVec := {a | weight a = 1}

theorem compact_sphere3 : IsCompact sphere3 := by
  have ht : IsCompact {a : LocalVec | ∀ i, a i ∈ Metric.closedBall (0 : ℂ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  apply ht.of_isClosed_subset (isClosed_eq (show Continuous weight by unfold weight; fun_prop)
    continuous_const)
  intro a ha i
  have h : ‖a i‖^2 ≤ 1 := (Finset.single_le_sum (f := fun j => ‖a j‖^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq ha
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith

def atoms : Set Op :=
  (fun p : LocalVec × LocalVec => outer (productVec p.1 p.2)) '' (sphere3 ×ˢ sphere3)

theorem compact_atoms : IsCompact atoms := by
  refine (compact_sphere3.prod compact_sphere3).image ?_
  change Continuous (fun p : LocalVec × LocalVec => fun i j : Ix =>
    productVec p.1 p.2 i * conj (productVec p.1 p.2 j))
  unfold productVec
  fun_prop

theorem compact_hull : IsCompact (convexHull ℝ atoms) := by
  rw [hull_eq]
  exact isCompact_iUnion fun _ => compact_combinations compact_atoms _

theorem sep_hull {A : Op} (h : A ∈ convexHull ℝ atoms) : Sep A := by
  obtain ⟨ι, fi, z, w, hz, _, hp, _, rfl⟩ := eq_pos_convex_span_of_mem_convexHull h
  let _ : Fintype ι := fi
  apply Sep.sum
  intro i
  obtain ⟨⟨a,b⟩, _, ha⟩ := hz (mem_range_self i)
  rw [← ha]
  exact Sep.scale (hp i).le (Sep.product a b)

def tr : Op →ₗ[ℝ] ℝ := Complex.reLm.comp (Matrix.traceLinearMap Ix ℝ ℂ)

theorem tr_outer (v : Ket) : tr (outer v) = (mass v).re := by
  change (Matrix.trace (vecMulVec v (star v))).re = _
  rw [trace_vecMulVec]
  simp only [dotProduct, Fintype.sum_prod_type_right, Pi.star_apply, Complex.star_def, mass]

theorem tr_product (a b : LocalVec) :
    tr (outer (productVec a b)) = weight a * weight b := by
  rw [tr_outer]
  simp only [mass, productVec, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re]
  simp only [map_mul, weight, Complex.sq_norm, Finset.sum_mul, Finset.mul_sum]

theorem tr_atom {M : Op} (h : M ∈ atoms) : tr M = 1 := by
  obtain ⟨⟨a,b⟩, ⟨ha,hb⟩, rfl⟩ := h
  exact (tr_product a b).trans (by change weight a = 1 at ha; change weight b = 1 at hb; rw [ha,hb,mul_one])

theorem normalized_atom (a : LocalVec) (ha : a ≠ 0) :
    ∃ u ∈ sphere3, ∃ r : ℝ, 0 < r ∧ a = r • u := by
  have hw : 0 < weight a := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.mpr hi) _⟩
  let r := Real.sqrt (weight a)
  have hr : 0 < r := Real.sqrt_pos.mpr hw
  refine ⟨r⁻¹ • a, ?_, r, hr, (smul_inv_smul₀ hr.ne' a).symm⟩
  change weight _ = 1
  simp only [weight, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr), mul_pow, ← Finset.mul_sum, inv_pow]
  change (r^2)⁻¹ * weight a = 1
  rw [show r^2 = weight a from Real.sq_sqrt hw.le, inv_mul_cancel₀ hw.ne']

theorem scale_atom (a b : LocalVec) (r s : ℝ) :
    outer (productVec (r • a) (s • b)) = ((r*s)^2) • outer (productVec a b) := by
  ext i j
  simp [outer, vecMulVec_apply, productVec, Complex.real_smul]
  ring

#print axioms compact_hull
#print axioms tr_atom
end Qutrit

namespace Qutrit
open Matrix Set
open scoped Matrix.Norms.Elementwise

abbrev TestFn := Op →ₗ[ℝ] ℝ

def PositiveOnProducts (F : TestFn) : Prop :=
  ∀ a b : LocalVec, 0 ≤ F (outer (productVec a b))

theorem Sep.evaluate {F : TestFn} (hf : PositiveOnProducts F) {A : Op} (ha : Sep A) :
    0 ≤ F A := by
  induction ha with
  | zero => simp
  | product a b => exact hf a b
  | add _ _ hi hj => rw [map_add]; exact add_nonneg hi hj
  | scale hr _ hi => rw [map_smul]; exact mul_nonneg hr hi

theorem atom_positive {F : TestFn} (hf : ∀ M ∈ atoms, 0 < F M) :
    PositiveOnProducts F := by
  intro a b
  by_cases ha : a = 0
  · have he : productVec a b = 0 := by ext; simp [ha, productVec]
    simp [he, outer]
  by_cases hb : b = 0
  · have he : productVec a b = 0 := by ext; simp [hb, productVec]
    simp [he, outer]
  obtain ⟨u,hu,r,_,rfl⟩ := normalized_atom a ha
  obtain ⟨v,hv,s,_,rfl⟩ := normalized_atom b hb
  rw [scale_atom, map_smul]
  exact mul_nonneg (sq_nonneg _) (hf _ ⟨(u,v),⟨hu,hv⟩,rfl⟩).le

def basisAtom (i : Ix) : Op := outer (productVec (Pi.single i.1 1) (Pi.single i.2 1))

theorem basis_mem (i : Ix) : basisAtom i ∈ atoms := by
  have h (j : Tri) : Pi.single j 1 ∈ sphere3 := by
    change weight _ = 1
    unfold weight
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  exact ⟨(Pi.single i.1 1, Pi.single i.2 1), ⟨h i.1,h i.2⟩, rfl⟩

theorem basis_sum : ∑ i : Ix, basisAtom i = (1 : Op) := by
  have he (i : Ix) : productVec (Pi.single i.1 1) (Pi.single i.2 1) = Pi.single i 1 := by
    funext j
    by_cases hi : j.1 = i.1 <;> by_cases hj : j.2 = i.2 <;>
      simp [productVec, Pi.single_apply, Prod.ext_iff, hi, hj]
  simp only [basisAtom, he]
  ext j k
  simp [Matrix.sum_apply, outer, vecMulVec_apply, Pi.single_apply, Matrix.one_apply]

theorem separate {A : Op} (ht : tr A = 1) (hb : ¬ Sep A) :
    ∃ F : TestFn, PositiveOnProducts F ∧ F 1 = 1 ∧ F A < 0 := by
  let _ : LocallyConvexSpace ℝ Op := inferInstanceAs (LocallyConvexSpace ℝ (Ix → Ix → ℂ))
  have hn : A ∉ convexHull ℝ atoms := fun h => hb (sep_hull h)
  obtain ⟨f,u,hu,hf⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ atoms) compact_hull.isClosed hn
  let g : TestFn := f.toLinearMap - u • tr
  have hg : ∀ M ∈ atoms, 0 < g M := by
    intro M hM
    simpa [g, tr_atom hM, sub_pos] using hf M (subset_convexHull ℝ atoms hM)
  have ht' : g A < 0 := by simpa [g, ht, sub_neg] using hu
  have h1 : 0 < g 1 := by
    rw [← basis_sum, map_sum]
    exact Finset.sum_pos (fun i _ => hg _ (basis_mem i)) Finset.univ_nonempty
  refine ⟨(g 1)⁻¹ • g, ?_, ?_, ?_⟩
  · exact fun a b => mul_nonneg (inv_pos.mpr h1).le (atom_positive hg a b)
  · exact inv_mul_cancel₀ h1.ne'
  · exact mul_neg_of_pos_of_neg (inv_pos.mpr h1) ht'

theorem sep_iff_dual {A : Op} (ht : tr A = 1) :
    Sep A ↔ ∀ F : TestFn, PositiveOnProducts F → F 1 = 1 → 0 ≤ F A := by
  refine ⟨fun h _ hf _ => h.evaluate hf, fun h => ?_⟩
  by_contra hb
  obtain ⟨F,hF,h1,hn⟩ := separate ht hb
  exact hn.not_ge (h F hF h1)

#print axioms sep_iff_dual
end Qutrit
