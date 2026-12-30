import GridSix

namespace V13.Shell

abbrev Plane := ℤ × ℤ × ℤ
abbrev Mon := ℤ × ℕ × ℕ

def D : ℤ := 10000000

def linear (l : Plane) (x y : Formula) : Formula :=
  .plus (.plus (.c (D*l.1)) (.mul (.c l.2.1) x)) (.mul (.c l.2.2) y)

def value (l : Plane) (x y : ℝ) : ℝ := l.1 + l.2.1 * x + l.2.2 * y

def expand (x y : Formula) : List Mon → Formula
  | [] => .c 0
  | (v,i,j)::tail => .plus (.mul (.mul (.c v) (.pow x i)) (.pow y j)) (expand x y tail)

inductive Block where
  | square (p : List Mon)
  | pair (a b : Plane) (p : List Mon)

def block (x y : Formula) : Block → Formula
  | .square p => .pow (expand x y p) 2
  | .pair a b p => .mul (.mul (linear a x y) (linear b x y)) (.pow (expand x y p) 2)

def packForm (x y : Formula) : List Block → Formula
  | [] => .c 0
  | t::ts => .plus (block x y t) (packForm x y ts)

def permitted (L : List Plane) : Block → Bool
  | .square _ => true
  | .pair a b _ => decide (a ∈ L ∧ b ∈ L)

def stretchX : Formula := .mul (.c D) .argX
def stretchY : Formula := .mul (.c D) .argY
def whole := packForm stretchX stretchY

def localForm (a b : ℤ) :=
  packForm (.plus (.c a) (.mul (.c 9999000) .argX)) (.plus (.c b) (.mul (.c 9999000) .argY))

def diff (a b : ℤ) (ts : List Block) : Formula :=
  .sub (.mul (.c (10000^3)) (whole ts)) (.mul (.c (9999^3)) (localForm a b ts))

theorem evalLin (a : Plane) (x y : ℝ) :
    (linear a stretchX stretchY).run x y = (D:ℝ)*value a x y := by
  simp only [linear,stretchX,stretchY,Formula.run,Int.cast_mul,value];ring

theorem nonneg {L : List Plane} {x y : ℝ} (h : ∀ l ∈ L, 0 ≤ value l x y)
    (ts : List Block) (ok : ts.all (permitted L) = true) :
    0 ≤ (whole ts).run x y := by
  unfold whole
  induction ts with
  | nil => simp [packForm,Formula.run]
  | cons t ts ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [packForm,Formula.run]
    apply add_nonneg _ (ih ok.2)
    cases t with
    | square p => exact sq_nonneg _
    | pair a b p =>
      have e := ok.1
      rw [permitted,decide_eq_true_eq] at e
      rw [block,Formula.run,Formula.run,Formula.run,evalLin,evalLin]
      have d : 0 ≤ (D:ℝ) := by norm_num [D]
      exact mul_nonneg (mul_nonneg (mul_nonneg d (h _ e.1)) (mul_nonneg d (h _ e.2)))
        (sq_nonneg _)

theorem packAt (x y x' y' : Formula) (r s u v : ℝ)
    (hx : x.run r s = x'.run u v) (hy : y.run r s = y'.run u v)
    (ts : List Block) :
    (packForm x y ts).run r s = (packForm x' y' ts).run u v := by
  have aux (p : List Mon) : (expand x y p).run r s = (expand x' y' p).run u v := by
    induction p with
    | nil => rfl
    | cons m p ih =>
      obtain ⟨w,i,j⟩ := m
      simp only [expand,Formula.run,hx,hy,ih]
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases t <;> simp only [packForm,Formula.run,block,linear,aux,hx,hy,ih]

noncomputable def shift (a : ℤ) (x : ℝ) := (1-(9999:ℝ)/10000)*((a:ℝ)/1000) + (9999:ℝ)/10000*x

theorem evalLocal (a b : ℤ) (ts : List Block) (x y : ℝ) :
    (localForm a b ts).run x y = (whole ts).run (shift a x) (shift b y) := by
  apply packAt
  · norm_num [Formula.run,stretchX,D,shift];ring
  · norm_num [Formula.run,stretchY,D,shift];ring

def residue (u v : ℤ) (rest : List Mon) : Formula :=
  .plus (.plus (.mul (.c u) .argX) (.mul (.c v) .argY)) (expand .argX .argY rest)

def maximum (rest : List Mon) : ℤ := (rest.map (fun t => |t.1|)).sum

theorem expansionBound {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (ts : List Mon) :
    (expand .argX .argY ts).run x y ≤ (maximum ts:ℝ) := by
  induction ts with
  | nil => simp [expand,maximum,Formula.run]
  | cons a ts ih =>
    obtain ⟨w,i,j⟩ := a
    have e : maximum ((w,i,j)::ts) = |w| + maximum ts := by simp [maximum]
    rw [e,Int.cast_add,Int.cast_abs]
    simp only [expand,Formula.run]
    apply add_le_add _ ih
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_pow,abs_pow]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hy)).trans
      (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx))

end V13.Shell
