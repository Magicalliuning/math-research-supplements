import Tangent
import Thin
open Matrix
noncomputable section
namespace V13.Orbit

abbrev Coord := Fin 5 → ℝ

def frame (z : Coord) : Sq :=
  !![z 0, z 2, z 3; z 2, z 1, z 4; z 3, z 4, 0]

theorem frameSym (z : Coord) : (frame z).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [frame]

theorem frameTrace (z : Coord) : (frame z).trace = z 0+z 1 := by
  simp [Matrix.trace,Fin.sum_univ_succ,frame]

theorem framePair (z : Coord) (x y : E) :
    pair (frame z) x y =
      z 0*x 0*y 0+z 1*x 1*y 1+z 2*(x 0*y 1+x 1*y 0)+
      z 3*(x 0*y 2+x 2*y 0)+z 4*(x 1*y 2+x 2*y 1) := by
  rw [pair_eq]
  simp [frame,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  ring

def linPair (x y : E) : Coord →ₗ[ℝ] ℝ where
  toFun z := pair (frame z) x y
  map_add' := by intros; simp only [framePair,Pi.add_apply];ring
  map_smul' := by intros; simp only [framePair,Pi.smul_apply,smul_eq_mul,RingHom.id_apply];ring

def target (R : E) : Coord →ₗ[ℝ] ℝ where
  toFun z := (frame z).trace*‖R‖^2 - 3*pair (frame z) R R
  map_add' := by intros; simp only [frameTrace,framePair,Pi.add_apply]; ring
  map_smul' := by
    intros; simp only [frameTrace,framePair,Pi.smul_apply,smul_eq_mul,RingHom.id_apply];ring

def sample (u : E) : Coord :=
  ![(u 0)^2-(u 2)^2,(u 1)^2-(u 2)^2,u 0*u 1,u 0*u 2,u 1*u 2]

theorem samplePair (x y u : E) :
    linPair x y (sample u) =
    inner ℝ u x * inner ℝ u y - (u 2)^2 * inner ℝ x y := by
  change pair (frame (sample u)) x y = _
  rw [framePair]
  simp [sample,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_succ]
  ring

theorem sampleTarget (R u : E) : target R (sample u) = contrast R u := by
  change (frame (sample u)).trace * ‖R‖^2 - 3 * linPair R R (sample u) = _
  rw [samplePair,real_inner_self_eq_norm_sq,contrast,frameTrace]
  have val : sample u 0+sample u 1 = ‖u‖^2-3*(u 2)^2 := by
    rw [← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct]
    simp [sample,dotProduct,Fin.sum_univ_succ]
    ring
  rw [val];ring

variable {ι : Type} [Fintype ι] {v : ι → E} {p : ι → ι} {r : ι}

def stress (v : ι → E) (r : ι) (p : ι → ι) :=
  ∃ (s : Finset ι) (q : ι → ℝ), s.card ≤ 5 ∧ (∀ i ∈ s, i ∈ tight v r p ∧ 0 ≤ q i) ∧
    ∀ u : E, contrast (spoke v r) u = ∑ i ∈ s, q i * loss v p u i

theorem five (h : Shape v) (w : works v r p) (m : maximal v r p) : stress v r p := by
  classical
  let f (i) := linPair (spoke v i) (v i-v (p i))
  let t := (tight v r p).toFinset
  have mem (i) : i ∈ t ↔ i ∈ tight v r p := Set.mem_toFinset
  have ok (z) (ok : Halfspace.accepts t f z) : target (spoke v r) z ≤ 0 :=
    stationarity h w m (frameSym z) (fun i hi => ok i ((mem i).mpr hi))
  obtain ⟨s,sub,size,q,nn,val⟩ := Halfspace.sparse t f _ ok
  have sz : s.card ≤ 5 := by simpa [Coord,Module.finrank_pi] using size
  refine ⟨s,q,sz,fun i hi => ⟨(mem i).mp (sub hi),nn i hi⟩,fun u => ?_⟩
  rw [← sampleTarget,val]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have act := ((mem i).mp (sub hi)).2
  have zero : inner ℝ (spoke v i) (v i-v (p i)) = 0 := by
    rw [show v i - v (p i) = -(v (p i)-v i) by abel,inner_neg_right]
    exact neg_eq_zero.mpr act
  unfold f
  rw [samplePair,zero,mul_zero,sub_zero,loss]

end V13.Orbit
