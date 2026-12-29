import APPT
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Topology
open Matrix Zeta2
open scoped ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Witness
noncomputable section

def weighted (n : ℕ) (s : Set Op) : Set Op :=
  (fun p : (Fin n → ℝ) × (Fin n → Op) => ∑ i, p.1 i • p.2 i) ''
    ((stdSimplex ℝ (Fin n)) ×ˢ {p | ∀ i, p i ∈ s})

theorem weighted_compact (n : ℕ) {s : Set Op} (h : IsCompact s) :
    IsCompact (weighted n s) := by
  apply ((isCompact_stdSimplex ℝ (Fin n)).prod
    (isCompact_pi_infinite (s:=fun _ : Fin n => s) (fun _ => h))).image
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)

theorem hull_eq (s : Set Op) : convexHull ℝ s =
    ⋃ i : Fin (Module.finrank ℝ Op+2), weighted i.val s := by
  classical
  ext M
  rw [Set.mem_iUnion]
  constructor
  · intro hm
    obtain ⟨ι,fin,z,w,hz,hi,hw,h1,h2⟩ := eq_pos_convex_span_of_mem_convexHull hm
    let e := (Fintype.equivFin ι).symm
    have hle := (vectorSpan ℝ (Set.range z)).finrank_le
    have hcard := hi.card_le_finrank_succ
    refine ⟨⟨Fintype.card ι,by omega⟩,(w ∘ e,z ∘ e),?_,?_⟩
    · exact ⟨⟨fun i => (hw _).le,(e.sum_comp w).trans h1⟩,
        fun i => hz (Set.mem_range_self _)⟩
    · exact (e.sum_comp (fun j => w j • z j)).trans h2
  · rintro ⟨n,⟨w,z⟩,⟨hw,hz⟩,rfl⟩
    exact (convex_convexHull ℝ s).sum_mem (w:=w) (z:=z) (fun i _ => hw.1 i) hw.2
      (fun i _ => subset_convexHull ℝ s (hz i))

theorem compact_hull {s : Set Op} (h : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  rw [hull_eq]
  exact isCompact_iUnion fun _ => weighted_compact _ h

abbrev E := EuclideanSpace ℂ I3
def products : Set Op :=
  (fun v : E × E => ket v.1.ofLp ⊗ₖ ket v.2.ofLp) ''
    (Metric.sphere 0 1 ×ˢ Metric.sphere 0 1)
theorem products_compact : IsCompact products := by
  apply ((isCompact_sphere (0:E) 1).prod (isCompact_sphere (0:E) 1)).image
  apply continuous_matrix
  rintro ⟨i,a⟩ ⟨j,b⟩
  change Continuous fun p : E × E => p.1.ofLp i * star (p.1.ofLp j) *
    (p.2.ofLp a * star (p.2.ofLp b))
  fun_prop

theorem sep_hull : convexHull ℝ products ⊆ {X | Sep X} := by
  apply convexHull_min
  · rintro _ ⟨⟨x,y⟩,_,rfl⟩
    exact Sep.product (ket_pos _) (ket_pos _)
  · intro A ha B hb a b h1 h2 _
    exact Sep.add (Sep.scale h1 ha) (Sep.scale h2 hb)

theorem product_mem {x y : I3 → ℂ} (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1) :
    ket x ⊗ₖ ket y ∈ convexHull ℝ products := by
  have h (u : I3 → ℂ) (hu : star u ⬝ᵥ u = 1) :
      (WithLp.toLp 2 u : E) ∈ Metric.sphere 0 1 := by
    let a : E := WithLp.toLp 2 u
    have h1 : inner ℂ a a = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
      exact hu
    have ht := congrArg Complex.re h1
    rw [inner_self_eq_norm_sq_to_K] at ht
    rw [Metric.mem_sphere,dist_zero_right]
    change ‖a‖ = 1
    change ((‖a‖:ℂ)^2).re = (1:ℂ).re at ht
    rw [← Complex.ofReal_pow,Complex.ofReal_re,Complex.one_re] at ht
    nlinarith [norm_nonneg a]
  exact subset_convexHull ℝ products
    ⟨(WithLp.toLp 2 x,WithLp.toLp 2 y),⟨h x hx,h y hy⟩,rfl⟩


end
end Wave.Witness
#print axioms Wave.Witness.compact_hull

