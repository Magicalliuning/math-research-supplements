import RadialTriangle

/-! Exact 5,5,2 radii. The equalities hold for every continuous function. -/
noncomputable section
open Set MeasureTheory SquareFan
namespace RadialTriangle

lemma avg_double {f : ℝ → ℝ} (hf : Continuous f) (a c : ℝ) (hac : a ≠ c) :
    avg f a a c = 2*(dd f a a-dd f a c)/(a-c) := by
  rw [avg_flip hf,avg_prim hf _ _ _ hac]

set_option maxHeartbeats 1800000 in
theorem two_marginals {f : ℝ → ℝ} (hf : Continuous f) :
    566*(avg f 0 2 3 + avg f 0 4 5) +
    356*(avg f 0 2 2 + avg f 1 4 4) +
    215*(avg f 0 1 3 + avg f 2 2 5) +
    1578*(avg f 0 3 4 + avg f 2 5 5) +
    2*(avg f 1 2 3 + avg f 1 4 5) +
    601*(avg f 1 4 4 + avg f 3 5 5) +
    601*(avg f 2 4 5 + avg f 3 5 5) +
    319*(avg f 2 2 5 + avg f 4 4 5) +
    947*(avg f 2 4 5 + avg f 4 5 5)
     = 10370 * avg f 5 5 0 := by
  simp (disch := norm_num) only [avg_double hf, avg_prim hf]
  norm_num [dd]
  ring

set_option maxHeartbeats 900000 in
theorem one_marginal {f : ℝ → ℝ} (hf : Continuous f) :
    566*avg f 0 2 2 +
    356*avg f 1 2 2 +
    215*avg f 2 1 2 +
    1578*avg f 2 2 1 +
    2*avg f 0 2 2 +
    601*avg f 2 1 1 +
    601*avg f 1 1 0 +
    319*avg f 2 2 0 +
    947*avg f 2 1 0 = 5185*avg f 2 2 0 := by
  simp (disch := norm_num) only [avg_double hf, avg_prim hf]
  norm_num [dd]
  ring

#print axioms two_marginals
#print axioms one_marginal
end RadialTriangle
