import Coefficients
import Mathlib.Tactic.FinCases

open Set
noncomputable section
namespace V13

def wide (K : Set E) (r : E) (q : ℝ) :=
  ∃ C ∈ K, inner ℝ (r-centroid K) (C-centroid K) = 0 ∧
    q * ‖r-centroid K‖ ≤ ‖C-centroid K‖

variable {ι : Type} [Fintype ι] {v : ι → E} {r : ι} {n : ℕ} {q : ℝ}

theorem fromHeight (h : Body (hull v)) (cert : RadiusCert n q)
    (ne : v r ≠ centroid (hull v))
    (height : ∀ i, Walk (hull v) (centroid (hull v)) (n+1) (v r) (v i)) :
    wide (hull v) (v r) q := by
  obtain ⟨i,low⟩ := opposite h (v r-centroid (hull v)) r
  rw [real_inner_self_eq_norm_sq] at low
  obtain ⟨a,b,c,cap,pos,cut⟩ := cert
  exact sectionBound cap pos cut h (height i) ne low

theorem rootNe {K : Set E} {x : E} (h : Body K) (m : monoAt K x) :
    x ≠ centroid K := by
  intro eq
  exact ((m x).mpr rfl).1.2 (eq.symm ▸ h.inside)

/-- Covers every branching type, with no prior geometric exclusions. -/
theorem thirteen (h : Shape v) (size : Fintype.card ι ≤ 13)
    (m : monoAt (hull v) (v r)) : wide (hull v) (v r) (3695/10000) := by
  obtain ⟨p,w⟩ := works_of_mono h m
  apply fromHeight h.body cert12 (rootNe h.body m)
  intro i
  obtain ⟨k,lt,path⟩ := rootWalk h w i
  exact path.pad (by omega)

/-- Vertex list along the undirected path, with the shorter arm first. -/
def pathRoot (k : Fin 7) : Fin 13 := ⟨k.val,by omega⟩
def toward (k : Fin 7) (j : Fin 13) : Fin 13 :=
  if h : j.val < k.val then ⟨j.val+1,by omega⟩
  else ⟨j.val-1,by omega⟩

def depth (k : Fin 7) (j : Fin 13) := j.val - k.val + (k.val - j.val)
theorem closer (k : Fin 7) (j : Fin 13) (ne : j ≠ pathRoot k) :
    depth k j = depth k (toward k j) + 1 := by
  have nj : j.val ≠ k.val := fun e => ne (Fin.ext e)
  unfold depth toward
  split <;> simp only <;> omega

def sectionRatio (k : Fin 7) : ℝ :=
  ![3695,3730,3772,3825,3893,3981,4104] k / 10000

theorem seven (k : Fin 7) : RadiusCert (11-k.val) (sectionRatio k) := by
  fin_cases k
  · exact cert12
  · exact cert11
  · exact cert10
  · exact cert9
  · exact cert8
  · exact cert7
  · exact cert6

theorem pathWalk {v : Fin 13 → E} {k : Fin 7}
    (h : Shape v) (w : works v (pathRoot k) (toward k)) (i : Fin 13) :
    Walk (hull v) (centroid (hull v)) (depth k i) (v (pathRoot k)) (v i) := by
  let g := centroid (hull v)
  have mem (j) : v j ∈ hull v := subset_convexHull ℝ _ (mem_range_self j)
  by_cases ne : i = pathRoot k
  · subst i
    rw [show depth k (pathRoot k) = 0 by simp [depth,pathRoot]]
    exact .nil (mem _)
  have ap {t A B} (walk : Walk (hull v) g t A B)
      (edge : canStep (B-g) (v i-g)) : Walk (hull v) g (t+1) A (v i) := by
    induction walk with
    | nil m => exact .cons m edge (.nil (mem _))
    | cons m f _ recT => exact .cons m f (recT edge)
  have tail := pathWalk h w (toward k i)
  have e := (step_iff _ _ _).mp ((arrow_iff h _ _).mp (w i ne).2)
  rw [closer k i ne]
  exact ap tail e
termination_by depth k i
decreasing_by have := closer k i ne; omega

theorem pathSection {v : Fin 13 → E} (h : Shape v) (k : Fin 7)
    (w : works v (pathRoot k) (toward k)) :
    monoAt (hull v) (v (pathRoot k)) ∧ wide (hull v) (v (pathRoot k)) (sectionRatio k) := by
  have m := mono_of_works h w
  refine ⟨m,fromHeight h.body (seven k) (rootNe h.body m) ?_⟩
  intro i
  exact (pathWalk h w i).pad (by unfold depth; omega)

/-- Path criterion using only dot products with the actual centroid. -/
theorem pathRadius {v : Fin 13 → E} (h : Shape v) (k : Fin 7)
    (edges : ∀ i, i ≠ pathRoot k →
      0 ≤ inner ℝ (v i-centroid (hull v)) (v (toward k i)-v i)) :
    wide (hull v) (v (pathRoot k)) (sectionRatio k) := by
  apply (pathSection h k _).2
  intro i ne
  refine ⟨fun eq => ?_,(arrow_iff h _ _).mpr (edges i ne)⟩
  have d := closer k i ne
  rw [eq] at d
  omega

end V13
