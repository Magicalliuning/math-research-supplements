import Fan

open Set
noncomputable section
namespace V13.Tet

structure P where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

namespace P
def vec (p : P) : E := pt p.x p.y p.z
def plus (p q : P) : P := ⟨p.x+q.x,p.y+q.y,p.z+q.z⟩
def minus (p q : P) : P := ⟨p.x-q.x,p.y-q.y,p.z-q.z⟩
def times (p : P) (n : ℤ) : P := ⟨n*p.x,n*p.y,n*p.z⟩
def dot (p q : P) := p.x*q.x+p.y*q.y+p.z*q.z
def cross (p q : P) : P := ⟨p.y*q.z-p.z*q.y,p.z*q.x-p.x*q.z,p.x*q.y-p.y*q.x⟩
def origin : P := ⟨0,0,0⟩

@[simp] theorem plus_vec (p q : P) : (p.plus q).vec = p.vec + q.vec := by
  ext j; fin_cases j <;> simp [vec,pt,plus]
@[simp] theorem minus_vec (p q : P) : (p.minus q).vec = p.vec - q.vec := by
  ext j; fin_cases j <;> simp [vec,pt,minus]
@[simp] theorem times_vec (p : P) (n : ℤ) : (p.times n).vec = (n:ℝ) • p.vec := by
  ext j; fin_cases j <;> simp [vec,pt,times]
@[simp] theorem vec_origin : origin.vec = 0 := by
  ext j; fin_cases j <;> simp [vec,pt,origin]

theorem dot_cast (p q : P) : (p.dot q : ℝ) = inner ℝ p.vec q.vec := by
  simp [dot,vec,pt,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_succ]
  ring

def form (p : P) : E →ₗ[ℝ] ℝ where
  toFun x := inner ℝ p.vec x
  map_add' _ _ := inner_add_right _ _ _
  map_smul' _ _ := real_inner_smul_right _ _ _

@[simp] theorem applyVec (p q : P) : p.form q.vec = (p.dot q : ℝ) :=
  (dot_cast _ _).symm

theorem formula (p : P) (w : E) :
    p.form w = p.x * w 0 + p.y * w 1 + p.z * w 2 := by
  change inner ℝ p.vec w = _
  simp [vec,pt,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_succ]
  ring
end P

structure Face where
  a : P
  b : P
  c : P

namespace Face

def tri (f : Face) : Triangle := ⟨f.a.vec,f.b.vec,f.c.vec⟩
def detZ (f : Face) := (f.b.cross f.c).dot f.a
def normal (f : Face) :=
  ((f.b.cross f.c).plus (f.c.cross f.a)).plus (f.a.cross f.b)
def direc (f : Face) : E →ₗ[ℝ] ℝ := (f.detZ:ℝ)⁻¹ • f.normal.form

theorem weight (f : Face) : f.tri.weight = (f.detZ:ℝ) := by
  simp [tri,Triangle.weight,mat,Matrix.det_fin_three,detZ,P.dot,P.cross,P.vec,pt]
  ring

theorem eval (f : Face) (p : P) :
    f.direc p.vec = (f.normal.dot p : ℝ) / f.detZ := by
  simp [direc,div_eq_inv_mul]

theorem hits (f : Face) (h : 0 < f.detZ) :
    f.direc f.tri.a = 1 ∧ f.direc f.tri.b = 1 ∧ f.direc f.tri.c = 1 := by
  have hn : (f.detZ:ℝ) ≠ 0 := by exact_mod_cast h.ne'
  change f.direc f.a.vec = 1 ∧ f.direc f.b.vec = 1 ∧ f.direc f.c.vec = 1
  rw [eval,eval,eval,div_eq_iff hn,div_eq_iff hn,div_eq_iff hn]
  simp [normal,P.plus,P.cross,P.dot,detZ]
  constructor <;> first | ring1 | constructor <;> ring

theorem sum (f : Face) (x : E) :
    (f.b.cross f.c).form x + (f.c.cross f.a).form x + (f.a.cross f.b).form x =
      f.normal.form x := by
  simp [P.formula,normal,P.plus]
  ring

theorem reconstruct (f : Face) (x : E) :
    (f.b.cross f.c).form x • f.a.vec + (f.c.cross f.a).form x • f.b.vec +
      (f.a.cross f.b).form x • f.c.vec = (f.detZ:ℝ) • x := by
  ext j
  fin_cases j <;> simp [P.formula,P.cross,P.dot,P.vec,pt,detZ] <;> ring

theorem member (f : Face) (h : 0 < f.detZ) {x : E} (hi : f.direc x ≤ 1)
    (a : 0 ≤ (f.b.cross f.c).form x) (b : 0 ≤ (f.c.cross f.a).form x)
    (c : 0 ≤ (f.a.cross f.b).form x) : x ∈ f.tri.region := by
  have pos : 0 < (f.detZ:ℝ) := by exact_mod_cast h
  have bound : (f.b.cross f.c).form x / f.detZ + (f.c.cross f.a).form x / f.detZ +
      (f.a.cross f.b).form x / f.detZ ≤ 1 := by
    rw [← add_div,← add_div,sum,div_eq_inv_mul]; exact hi
  have m := cellMem (a := f.a.vec) (b := f.b.vec) (c := f.c.vec)
    (div_nonneg a pos.le) (div_nonneg b pos.le) (div_nonneg c pos.le) bound
  rw [div_eq_inv_mul,div_eq_inv_mul,div_eq_inv_mul,mul_smul,mul_smul,mul_smul,
    ← smul_add,← smul_add,reconstruct,inv_smul_smul₀ pos.ne'] at m
  exact m

end Face
end V13.Tet
