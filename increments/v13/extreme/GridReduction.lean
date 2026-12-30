import ScalarPivot
import VertexGrid
import ExtremeAudit

/-!
With the geometric centroid evaluated at each lattice hull, this version
uses finitely many tests at fixed k and N, including the direction check.
No closedness assertion about the full-rank problem is used.
-/
open V13.Orbit.Extreme
noncomputable section
namespace V13.Orbit.Motion
variable {ι : Type} {r : ι} {p : ι → ι} {v : ι → E} {k N : ℕ}

def residual (v : ι → E) (p : ι → ι) (k : ℕ) (s : Finset ι) (q : ι → Fin (N+1)) :
    Six →ₗ[ℝ] ℝ := (∑ i ∈ s, ((q i).val:ℝ) • rowK v p k i) - target k • tr

theorem residual_iff {s : Finset ι} {q : ι → Fin (N+1)} :
    finitePSD (residual v p k s q) ↔
    ∀ u : E, target k * ‖u‖^2 ≤ ∑ i ∈ s, ((q i).val:ℝ) * rowK v p k i (projCoord u) := by
  rw [finitePSD_iff]
  simp only [residual,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,traceProj,sub_nonneg]

def finiteGrid (r : ι) (p : ι → ι) (k N : ℕ) :=
  ∀ a : Lattice ι N, box (decode a) r →
    ∃ (s : Finset ι) (q : ι → Fin (N+1)), s.card ≤ 6 ∧ (∀ i ∈ s, i ≠ r) ∧
      finitePSD (residual (decode a) p k s q)

theorem finiteGrid_iff : finiteGrid r p k N ↔ gridTest r p k N := by
  simp only [finiteGrid,gridTest,integerTest,residual_iff]

def finiteTests (n : ℕ) :=
  ∀ (r : Fin n) (p : Fin n → Fin n), rooted r p →
    ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ finiteGrid r p k N

theorem tests (n : ℕ) : n < minimum ↔ finiteTests n := by
  rw [lowerGrid]
  simp only [finiteTests,allGrid,finiteGrid_iff]

theorem tests14 : minimum = 14 ↔ finiteTests 13 := by
  rw [← tests]
  have := interval.2
  omega

theorem tests13 : minimum = 13 ↔ finiteTests 12 ∧ ¬finiteTests 13 := by
  rw [← tests,← tests];omega

open MeasureTheory
theorem originalCount (n : ℕ) : ¬finiteTests n ↔
    ∃ m ≤ n, ∃ v : Fin m → EuclideanSpace ℝ (Fin 3),
      Function.Injective v ∧
      let K := convexHull ℝ (Set.range v)
      K.extremePoints ℝ = Set.range v ∧
      (interior K).Nonempty ∧
      let G := (volume.real K)⁻¹ • ∫ x in K, x
      G ∈ interior K ∧
      ∃! x, x ∈ frontier K ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ y ∈ frontier K, y ≠ x → dist y x < ε → ‖y-G‖ < ‖x-G‖ := by
  rw [← tests,not_lt,V13.Orbit.Extreme.atMost]
  exact V13.Orbit.Extreme.original n

theorem pathGrid (j : Fin 7) (bad : ∀ N : ℕ, 0 < N →
    ¬finiteGrid (pathRoot j) (toward j) k N) : minimum ≤ 13 := by
  apply pathFailure (k:=k) j
  intro c
  obtain ⟨N,n,h⟩ := grid_iff.mp c
  exact bad N n (finiteGrid_iff.mpr h)

end V13.Orbit.Motion

#check V13.Orbit.Motion.originalCount
#print V13.Orbit.Motion.finiteTests
#print V13.Orbit.Motion.finiteGrid
#print V13.Orbit.Extreme.tripleTest
#print axioms V13.Orbit.Motion.tests
#print axioms V13.Orbit.Motion.tests13
#print axioms V13.Orbit.Motion.tests14
#print axioms V13.Orbit.Motion.originalCount
#print axioms V13.Orbit.Motion.pathGrid
