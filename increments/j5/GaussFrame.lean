import RationalTrial

/-! Gaussian rational arithmetic for the common orthogonal frame.
No square root or approximate diagonalization appears in the computation. -/
open Matrix
namespace Qutrit.Exact

def times (x y : Gauss) : Gauss :=
  (x.1*y.1 - x.2*y.2, x.1*y.2 + x.2*y.1)
def bar (x : Gauss) : Gauss := (x.1, -x.2)
def innerQ (v z : QKet) : Gauss := ∑ i, times (bar (v i)) (z i)

@[simp] theorem embed_re (z : Gauss) : (embed z).re = (z.1 : ℝ) := by simp [embed]
@[simp] theorem embed_im (z : Gauss) : (embed z).im = (z.2 : ℝ) := by simp [embed]

theorem embed_mul (x y : Gauss) : embed (times x y) = embed x * embed y := by
  apply Complex.ext <;> simp [times,Complex.mul_re,Complex.mul_im]

theorem embed_bar (x : Gauss) : embed (bar x) = star (embed x) := by
  apply Complex.ext <;> simp [bar]

theorem embed_sub (x y : Gauss) : embed (x-y) = embed x - embed y := by
  apply Complex.ext <;> simp

theorem embed_sum {I : Type} [Fintype I] (v : I → Gauss) :
    embed (∑ i, v i) = ∑ i, embed (v i) := by
  let g : Gauss →+ ℂ :=
    { toFun := embed
      map_zero' := by apply Complex.ext <;> simp
      map_add' := by intro x y; apply Complex.ext <;> simp }
  exact map_sum g v Finset.univ

theorem embed_inner (v z : QKet) :
    embed (innerQ v z) = overlap (column v) (column z) := by
  simp only [innerQ,embed_sum,embed_mul,embed_bar,overlap,column,dotProduct,Pi.star_apply]

def pivotQ (v z : QKet) : QKet :=
  fun i => times (innerQ v v) (z i) - times (innerQ v z) (v i)

theorem embed_pivot (v z : QKet) :
    column (pivotQ v z) = pivot (column v) (column z) := by
  funext i
  rw [column,pivotQ,embed_sub,embed_mul,embed_mul,embed_inner,embed_inner]
  rfl

def stageQ (k : Fin 9) (f : QCols) : QCols :=
  fun j => if k < j then pivotQ (f k) (f j) else f j

/-- Materialize each intermediate stage instead of recomputing all
earlier inner products for each requested coordinate. -/
abbrev Table := Vector (Vector (Vector Gauss 3) 3) 9

def tabulate (f : QCols) : Table :=
  Vector.ofFn fun i => Vector.ofFn fun j => Vector.ofFn fun k => f i (j,k)

def readTable (v : Table) : QCols := fun i p => v[i.val][p.1.val][p.2.val]

theorem tabulate_eq (f : QCols) : readTable (tabulate f) = f := by
  funext i p
  simp [readTable,tabulate]

def chainTable (f : QCols) : ℕ → Table
  | 0 => tabulate f
  | n+1 => if h : n < 9 then tabulate (stageQ ⟨n,h⟩ (readTable (chainTable f n)))
    else chainTable f n

def chainQ (f : QCols) (n : ℕ) : QCols := readTable (chainTable f n)

def projectQ (f : QCols) : QCols := chainQ f 9

theorem embed_stage (k : Fin 9) (f : QCols) :
    columns (stageQ k f) = stage k (columns f) := by
  funext j
  simp only [columns,stageQ,stage]
  split
  · exact embed_pivot _ _
  · rfl

theorem embed_chain (f : QCols) (n : ℕ) : columns (chainQ f n) = chain (columns f) n := by
  induction n with
  | zero => rw [chainQ,chainTable,tabulate_eq,chain]
  | succ n ih =>
    unfold chainQ at ih ⊢
    rw [chainTable,chain]
    split
    · rw [tabulate_eq,embed_stage,ih]
    · exact ih

theorem embed_project (f : QCols) : columns (projectQ f) = project (columns f) :=
  embed_chain _ _

def sizeQ (f : QCols) : QSpec := fun i => (innerQ (f i) (f i)).1

theorem embed_size (f : QCols) : cast (sizeQ f) = size (columns f) := by
  funext i
  change ((innerQ (f i) (f i)).1 : ℝ) = _
  rw [← embed_re,embed_inner]
  rfl

def valuesQ (q : Data) := q.2.1 * sizeQ (projectQ q.1)
def readingsQ (q : Data) := q.2.2 * sizeQ (projectQ q.1)

theorem cast_mul (x w : QSpec) : cast (x*w) = cast x * cast w := by
  funext i
  simp [cast]

theorem cast_values (q : Data) : cast (valuesQ q) = values (lift q) := by
  rw [valuesQ,cast_mul,embed_size,embed_project]; rfl

theorem cast_readings (q : Data) : cast (readingsQ q) = readings (lift q) := by
  rw [readingsQ,cast_mul,embed_size,embed_project]; rfl

#print axioms embed_project
#print axioms cast_values
#print axioms cast_readings
end Qutrit.Exact
