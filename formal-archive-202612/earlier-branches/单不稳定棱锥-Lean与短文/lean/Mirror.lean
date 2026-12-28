import Dot
namespace Pyramid
open Finset
namespace Graph
variable {k : ℕ} {X Y : ℕ → ℝ} {a h : ℝ} (g : Graph k X Y a h)
include g
theorem top_iff :
    topCorner k X a h ↔ strictVertex (vertices k X Y a h) (0,0,h/4) (a,0,h) := by
  constructor
  · intro hc
    refine ⟨(vertices_mem _ _ _ _ _ _).mpr (.inl rfl),?_⟩
    intro q hq hne
    rw [vertices_mem] at hq
    rcases hq with rfl|⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
    · contradiction
    · simp only [upPoint,radial]
      linarith only [hc i hi]
    · simp only [downPoint,radial]
      linarith only [hc i hi]
  · intro hu i hi
    have hm := (vertices_mem k X Y a h (upPoint X Y i)).mpr (.inr (.inl ⟨i,hi,rfl⟩))
    have ht := hu.2 _ hm (fun he => g.height.ne' (congrArg (fun q : Vtx => q.2.2) he))
    simp only [upPoint,radial] at ht
    linarith only [ht]

theorem strict_equiv (p : Vtx) :
    equilibrium k X Y a h p ↔ strictVertex (vertices k X Y a h) (0,0,h/4) p := by
  constructor
  · rintro (⟨rfl,ht⟩|⟨i,hi,hc,rfl|rfl⟩)
    · exact g.top_iff.mp ht
    · exact (g.corner_iff _ hi).mp hc
    · exact flip_strict ((g.corner_iff _ hi).mp hc)
  · intro hu
    rcases (vertices_mem _ _ _ _ _ _).mp hu.1 with rfl|⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
    · exact .inl ⟨rfl,g.top_iff.mpr hu⟩
    · exact .inr ⟨i,hi,(g.corner_iff _ hi).mpr hu,.inl rfl⟩
    · have hf := flip_strict hu
      rw [show flipY (downPoint X Y i) = upPoint X Y i by simp [upPoint,downPoint,flipY]] at hf
      exact .inr ⟨i,hi,(g.corner_iff _ hi).mpr hf,.inr rfl⟩

theorem unique_strict :
    (∃! p, strictVertex (vertices k X Y a h) (0,0,h/4) p) ↔ atMostOne k X Y a h := by
  have he : equilibrium k X Y a h = strictVertex (vertices k X Y a h) (0,0,h/4) :=
    funext (fun p => propext (g.strict_equiv p))
  rw [← he]
  exact g.uniqueness

theorem strict_lower
    (hu : ∃! p, strictVertex (vertices k X Y a h) (0,0,h/4) p) :
    16 ≤ (vertices k X Y a h).card := by
  have hm := g.unique_strict.mp hu
  rw [g.vertex_card hm]
  exact (g.to_mirror hm).bound
end Graph

set_option maxHeartbeats 1500000

theorem ex_graph : Graph 7 exX exY exA (1/100) := by
  have hm := ex_model
  have hr := ex_rim
  refine ⟨hr.length,hr.inc,by rw [hr.root.2],(hr.upper 6 (by decide)).le,
    fun i hi hi' => hr.positive i hi hi'.le,hr.last,ex_support,?_,hr.right,
    ?_,hm.high,?_,?_,?_,?_⟩
  · intro i hi
    simpa only [hr.root.1,sub_neg_eq_add] using hr.left i hi
  · simp only [graphArea,hr.root.2,mul_zero,sub_zero]
    exact add_pos_of_nonneg_of_pos (hr.area_nonneg _ le_rfl)
      (mul_pos hr.endX (hr.positive 7 (by decide) le_rfl))
  · simpa only [graphProjection,graphCentre,graphArea,graphMoment,hr.root.2,mul_zero,
      sub_zero,projectionX,baseX] using hm.centered
  · intro i hi
    interval_cases i <;> norm_num [exX,exY]
  · exact ⟨0,by decide,by norm_num [exX,exY]⟩
  · norm_num [exX,exY]

theorem ex_single :
    ∃! p, strictVertex (vertices 7 exX exY exA (1/100)) (0,0,(1/100)/4) p := by
  apply ex_graph.unique_strict.mpr
  have hroot : ∀ i, i ≤ 7 → corner 7 exX exY exA (1/100) i → i=0 := by
    intro i hi hc
    cases i with
    | zero => rfl
    | succ j =>
      have h := hc.1 j rfl
      have hj : j ≤ 6 := by omega
      interval_cases j <;> norm_num [block,exX,exY] at h
  intro i hi hc
  have he := hroot i hi hc
  subst i
  refine ⟨ex_rim.root.2,hroot,?_⟩
  intro h
  obtain ⟨j,hj,hb⟩ := ex_model.apexBlocked
  exact (not_lt.mpr hb) (h j hj)

def vertexCounts : Set ℕ :=
  {n | ∃ (k : ℕ) (X Y : ℕ → ℝ) (a h : ℝ),
    Graph k X Y a h ∧
    (∃! p, strictVertex (vertices k X Y a h) (0,0,h/4) p) ∧
    n = (vertices k X Y a h).card}

/-- Sharp bound for the finite coordinate representation. No assumption
about which endpoint lies on the axis or which vertex is unstable. -/
theorem mirror_minimum : IsLeast vertexCounts 16 := by
  constructor
  · refine ⟨7,exX,exY,exA,1/100,ex_graph,ex_single,?_⟩
    exact (ex_graph.vertex_card (ex_graph.unique_strict.mp ex_single)).symm
  · rintro n ⟨k,X,Y,a,h,g,hu,rfl⟩
    exact g.strict_lower hu

#print axioms Graph.top_iff
#print axioms Graph.strict_equiv
#print axioms Graph.unique_strict
#print axioms Graph.strict_lower
#print axioms ex_graph
#print axioms ex_single
#print axioms mirror_minimum
end Pyramid
