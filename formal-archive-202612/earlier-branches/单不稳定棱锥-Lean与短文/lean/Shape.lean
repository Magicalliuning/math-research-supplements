import Graph
namespace Pyramid
namespace Graph
variable {k : ℕ} {X Y : ℕ → ℝ} {a h : ℝ} (g : Graph k X Y a h)
include g

theorem root_shape (hm : atMostOne k X Y a h) :
    X 0 = -1 ∧ Y 0 = 0 ∧ corner k X Y a h 0 ∧ ¬topCorner k X a h := by
  obtain ⟨i,hi,hi'⟩ := g.far
  have hf := g.far_unstable i hi hi'
  obtain ⟨he,hu,ht⟩ := hm i hi hf
  have hiz : i=0 := by
    by_contra hn
    have hp : 0 < i := by omega
    have hik : i=k := by
      by_contra h'
      exact (ne_of_gt (g.inside i hp (by omega))) he
    subst i
    have h0 : X 0^2+Y 0^2=1 :=
      le_antisymm (g.unit 0 (by omega)) (hi'.ge.trans g.orient)
    exact hn (hu 0 (by omega) (g.far_unstable 0 (by omega) h0)).symm
  subst i
  have hx : X 0 < 1 := by
    have hk : X 1 ≤ 1 := by nlinarith [g.unit 1 g.length,sq_nonneg (Y 1)]
    exact (g.inc 0 g.length).trans_le hk
  rw [he] at hi'
  exact ⟨by nlinarith,he,hf,ht⟩

theorem endpoint_shape (hm : atMostOne k X Y a h) :
    0 < X k ∧ 0 < Y k ∧ ∃ j, j ≤ k ∧ 3*h^2/4 ≤ a*(X j-a) := by
  obtain ⟨h0,_,hr,ht⟩ := g.root_shape hm
  unfold topCorner at ht
  push Not at ht
  obtain ⟨j,hj,hb⟩ := ht
  have hjk := g.monoX j k hj le_rfl
  have hj0 := g.monoX 0 j (by omega) hj
  rw [h0] at hj0
  have hx : 0 < X k := by
    by_contra! hneg
    have hp : 0 < a := by linarith [g.support.1]
    have hq : X j-a < 0 := by linarith
    linarith only [hb,mul_neg_of_pos_of_neg hp hq,sq_nonneg h]
  have ha := (axis_inside a _ _ h hx g.height hj0 hjk (by linarith [sq_nonneg h])).2
  refine ⟨hx,?_,j,hj,hb⟩
  by_contra! hn
  have hy := le_antisymm hn g.yk
  have hu : corner k X Y a h k := by
    refine ⟨?_,fun h' => (lt_irrefl k h').elim,?_⟩
    · intro i hi
      have h' : X i < X k := by
        have := g.inc i (by omega)
        rwa [hi] at this
      unfold block
      rw [hy]
      linarith only [mul_neg_of_pos_of_neg hx (sub_neg.mpr h')]
    · unfold block
      rw [hy]
      linarith only [mul_neg_of_pos_of_neg hx (sub_neg.mpr ha),sq_nonneg h]
  exact (ne_of_gt g.length) ((hm 0 (by omega) hr).2.1 k le_rfl hu)

theorem to_mirror (hm : atMostOne k X Y a h) : MirrorData k X Y a h := by
  obtain ⟨h0,hy0,hr,_⟩ := g.root_shape hm
  obtain ⟨hx,hy,hb⟩ := g.endpoint_shape hm
  have r : Rim k X Y := by
    refine ⟨g.length,⟨h0,hy0⟩,hx,g.last,?_,g.inc,?_,g.right⟩
    · intro i hi
      rcases eq_or_lt_of_le (show i+1 ≤ k from hi) with he|he
      · rwa [he]
      exact g.inside _ (by omega) he
    · intro i hi
      simpa only [h0,sub_neg_eq_add] using g.left i hi
  refine ⟨r,g.sides,g.height,?_,hb,?_⟩
  · have hc := g.centered
    simpa only [graphProjection,graphCentre,graphArea,graphMoment,hy0,
      mul_zero,sub_zero,projectionX,baseX] using hc
  · intro i hi
    by_contra! hno
    have hc : corner k X Y a h (i+1) := by
      refine ⟨?_,fun _ => hno.2.1,hno.2.2⟩
      intro j hj
      rw [Nat.succ.inj hj]
      exact hno.1
    have := (hm 0 (by omega) hr).2.1 _ hi hc
    omega

theorem bound (hm : atMostOne k X Y a h) :
    graphCount k Y = 2*k+2 ∧ 16 ≤ graphCount k Y := by
  have hy0 := (g.root_shape hm).2.1
  have hy := (g.endpoint_shape hm).2.1
  have hc : graphCount k Y = 2*k+2 := by
    simp only [graphCount,hy0,if_true,ne_of_gt hy,if_false]
    omega
  exact ⟨hc,(g.to_mirror hm).bound.trans hc.ge⟩
end Graph

#print axioms Graph.root_shape
#print axioms Graph.endpoint_shape
#print axioms Graph.to_mirror
#print axioms Graph.bound
end Pyramid
