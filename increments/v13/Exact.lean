import FanCheck
import Main

noncomputable section
namespace V13.Tet
variable {I J : Type} [Fintype J]
    {v : I → P} {f : J → Face}

def Face.moment (q : Face) :=
  ((q.a.plus q.b).plus q.c).times q.detZ
def mass4 (f : J → Face) := 4 * ∑ j, (f j).detZ
def moment (f : J → Face) : P :=
  ⟨∑ j, (f j).moment.x,∑ j, (f j).moment.y,∑ j, (f j).moment.z⟩

theorem momentVec (f : J → Face) :
    (moment f).vec = ∑ j, (f j).tri.weight • (f j).tri.total := by
  have eq (j) : (f j).tri.weight • (f j).tri.total = (f j).moment.vec := by
    rw [Face.weight]; simp [Face.moment,Face.tri,Triangle.total]
  simp_rw [eq]
  ext i
  change (moment f).vec i = (EuclideanSpace.proj (𝕜:=ℝ) i) (∑ j, (f j).moment.vec)
  rw [map_sum]
  fin_cases i <;> simp [moment,P.vec,pt]

def score (v : I → P) (d : ℤ) (m : P) (i j : I) :=
  (((v i).times d).minus m).dot ((v j).minus (v i))

theorem scoreSound {d : ℤ} {m : P} (g : E) (eq : m.vec = (d:ℝ) • g)
    (i j : I) :
    (score v d m i j : ℝ) =
      (d:ℝ) * inner ℝ (labels v i - g) (labels v j - labels v i) := by
  unfold score labels
  rw [P.dot_cast,P.minus_vec,P.minus_vec,P.times_vec,eq,← smul_sub,real_inner_smul_left]

theorem witness [Nonempty J] {n : ℕ} {w u : Fin n → P} (h : Checks w f)
    (extreme : ∀ i j, j ≠ i → (u i).dot (w j) < (u i).dot (w i))
    {D : ℤ} {M : P} (d : mass4 f = D) (m : moment f = M) (pos : 0 < D)
    (r : Fin n) (p : Fin n → Fin n)
    (steps : ∀ i, i ≠ r → p i ≠ i ∧ 0 ≤ score w D M i (p i)) : attainable n := by
  have hs := realShape h u extreme
  let g := (D:ℝ)⁻¹ • M.vec
  have hp : (0:ℝ) < D := by exact_mod_cast pos
  have mEq : M.vec = (D:ℝ) • g := by unfold g; rw [smul_inv_smul₀ hp.ne']
  have eq : centroid (hull (labels w)) = g := by
    apply (checked h).center
    have massEq : (4:ℝ) * ∑ j, (f j).tri.weight = D := by
      simp only [Face.weight,← d,mass4,Int.cast_mul,Int.cast_ofNat,Int.cast_sum]
    rw [massEq,← momentVec,m,mEq]
  have tree : works (labels w) r p := by
    intro i ne
    obtain ⟨diff,b⟩ := steps i ne
    refine ⟨diff,(arrow_iff hs i _).mpr ?_⟩
    rw [eq]
    have t : (0:ℝ) ≤ score w D M i (p i) := by exact_mod_cast b
    rw [scoreSound g mEq] at t
    exact nonneg_of_mul_nonneg_right t hp
  have one := mono_of_works hs tree
  exact ⟨labels w,hs,hs.body.inside,labels w r,(one _).mpr rfl,fun x e => (one x).mp e⟩

end V13.Tet
