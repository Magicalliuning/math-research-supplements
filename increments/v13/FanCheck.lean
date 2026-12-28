import Facet

open Set
noncomputable section
namespace V13.Tet

variable {I J : Type} {v : I → P} {f : J → Face}

/-- Direct boundary inequalities or a positive multiple of the difference
of two supporting forms clear each barycentric sign test. -/
def side (v : I → P) (f : J → Face) (j : J) (w : P) :=
  (∀ i, 0 ≤ w.dot (v i)) ∨ ∃ k m n, (0 : ℤ) < m ∧ (0 : ℤ) < n ∧
    w.times n = (((f j).normal.times (f k).detZ).minus
      ((f k).normal.times (f j).detZ)).times m

def labels (v : I → P) := fun i => (v i).vec

theorem side_sound {j : J} {w : P} {x : E} (h : side v f j w)
    (pos : ∀ k, 0 < (f k).detZ) (mem : x ∈ hull (labels v))
    (hi : ∀ k, (f k).direc x ≤ (f j).direc x) : 0 ≤ w.form x := by
  rcases h with good|⟨k,m,n,hm,hn,eq⟩
  · have sub : range (labels v) ⊆ {p | 0 ≤ w.form p} := by
      rintro _ ⟨i,rfl⟩
      change 0 ≤ w.form (v i).vec
      rw [P.applyVec]; exact_mod_cast good i
    exact convexHull_min sub (convex_halfSpace_ge w.form.isLinear 0) mem
  · have pj : (0:ℝ) < (f j).detZ := by exact_mod_cast pos j
    have pk : (0:ℝ) < (f k).detZ := by exact_mod_cast pos k
    have cmp := hi k
    change ((f k).detZ:ℝ)⁻¹ * inner ℝ (f k).normal.vec x ≤
      ((f j).detZ:ℝ)⁻¹ * inner ℝ (f j).normal.vec x at cmp
    rw [← div_eq_inv_mul,← div_eq_inv_mul,div_le_div_iff₀ pk pj] at cmp
    have d := congrArg (fun q : P => inner ℝ q.vec x) eq
    simp only [P.times_vec,P.minus_vec,real_inner_smul_left,inner_sub_left] at d
    apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < n by exact_mod_cast hn)
    change (0:ℝ) ≤ (n:ℝ) * inner ℝ w.vec x
    rw [d]
    apply mul_nonneg (by exact_mod_cast hm.le)
    linarith only [cmp]

def distinct (a b : Face) :=
  b.normal.dot a.a < b.detZ ∨ b.normal.dot a.b < b.detZ ∨ b.normal.dot a.c < b.detZ

theorem distinct_sound {a b : Face} (ha : 0 < a.detZ) (hb : 0 < b.detZ)
    (ne : distinct a b) : a.direc ≠ b.direc := by
  intro eq
  obtain ⟨u,w,z⟩ := a.hits ha
  rw [eq] at u w z
  have test (p : P) (h : b.direc p.vec = 1) : ¬b.normal.dot p < b.detZ := by
    have nz : (b.detZ:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    rw [Face.eval,div_eq_iff nz,one_mul] at h
    exact not_lt.mpr (le_of_eq (by exact_mod_cast h.symm))
  exact ne.elim (test _ u) (fun t => t.elim (test _ w) (test _ z))

structure Checks (v : I → P) (f : J → Face) : Prop where
  origin : P.origin ∈ range v
  pts : ∀ j, (f j).a ∈ range v ∧ (f j).b ∈ range v ∧ (f j).c ∈ range v
  pos : ∀ j, 0 < (f j).detZ
  face : ∀ j i, (f j).normal.dot (v i) ≤ (f j).detZ
  unique : ∀ j k, j ≠ k → distinct (f j) (f k)
  sideA : ∀ j, side v f j ((f j).b.cross (f j).c)
  sideB : ∀ j, side v f j ((f j).c.cross (f j).a)
  sideC : ∀ j, side v f j ((f j).a.cross (f j).b)

theorem checked (h : Checks v f) :
    Fan (labels v) (fun j => (f j).tri) (fun j => (f j).direc) := by
  have incl (p) (hp : p ∈ range v) : p.vec ∈ range (labels v) := by
    obtain ⟨i,rfl⟩ := hp; exact mem_range_self i
  have le (j i) : (f j).direc (labels v i) ≤ 1 := by
    unfold labels
    rw [Face.eval,div_le_iff₀ (by exact_mod_cast h.pos j : (0:ℝ) < (f j).detZ),one_mul]
    exact_mod_cast h.face j i
  refine ⟨by simpa using incl _ h.origin,?_,?_,fun j => (f j).hits (h.pos j),le,?_,?_⟩
  · intro j
    obtain ⟨a,b,c⟩ := h.pts j
    exact ⟨incl _ a,incl _ b,incl _ c⟩
  · intro j
    rw [Face.weight]; exact_mod_cast h.pos j
  · intro j k eq
    exact by_contra fun ne => distinct_sound (h.pos j) (h.pos k) (h.unique _ _ ne) eq
  · intro j x hx hi
    have sub : range (labels v) ⊆ {y | (f j).direc y ≤ 1} := by
      rintro _ ⟨i,rfl⟩; exact le _ _
    exact (f j).member (h.pos j) (convexHull_min sub
      (convex_halfSpace_le (f j).direc.isLinear 1) hx)
      (side_sound (h.sideA j) h.pos hx hi) (side_sound (h.sideB j) h.pos hx hi)
      (side_sound (h.sideC j) h.pos hx hi)

theorem expose {x w : E} {S : Set E} (hx : x ∈ S)
    (h : ∀ y ∈ S, y ≠ x → inner ℝ w y < inner ℝ w x) :
    x ∈ (convexHull ℝ S).extremePoints ℝ := by
  have touchX : touch S (x-w) x := by
    refine ⟨hx,fun y hy ne => ?_⟩
    rw [sub_sub_cancel,inner_sub_right]; exact sub_neg.mpr (h y hy ne)
  have t := (touchHull _ _ _).mpr touchX
  rw [(convex_convexHull ℝ S).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff]
  refine ⟨t.1,fun bad => ?_⟩
  let l : E →ₗ[ℝ] ℝ := {
    toFun := fun y => inner ℝ w y
    map_add' := fun _ _ => inner_add_right _ _ _
    map_smul' := fun _ _ => real_inner_smul_right _ _ _ }
  have sub : convexHull ℝ S \ {x} ⊆ {y | l y < l x} := by
    rintro y ⟨hy,ne⟩
    have b := t.2 y hy ne
    rw [sub_sub_cancel,inner_sub_right] at b
    exact sub_neg.mp b
  exact lt_irrefl (l x) (convexHull_min sub (convex_halfSpace_lt l.isLinear _) bad)

theorem realShape [Fintype J] [Nonempty J] [Finite I] (h : Checks v f)
    (w : I → P) (strict : ∀ i j, j ≠ i → (w i).dot (v j) < (w i).dot (v i)) :
    Shape (labels v) := by
  have les (i j) (ne : j ≠ i) :
      inner ℝ (w i).vec (labels v j) < inner ℝ (w i).vec (labels v i) := by
    unfold labels; rw [← P.dot_cast,← P.dot_cast]; exact_mod_cast strict i j ne
  refine ⟨?_,Subset.antisymm extremePoints_convexHull_subset ?_,(checked h).full⟩
  · intro i j eq
    exact by_contra fun ne => (les j i ne).ne (congrArg _ eq)
  · rintro _ ⟨i,rfl⟩
    apply expose (w := (w i).vec) (mem_range_self _)
    rintro _ ⟨j,rfl⟩ ne
    exact les i j (fun a => ne (congrArg _ a))

end V13.Tet
