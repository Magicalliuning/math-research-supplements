import Geometry
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Edge
open Wave.Witness Wave.Mom
noncomputable section

def innerLeft (k : ℕ) : ℤ := if k=3 then 6 else 5
def innerBottom (k : ℕ) : ℤ := if k=3 then 0 else 1
def innerTop (k : ℕ) : ℤ := if k=3 then 1 else 4
def inner (k : ℕ) (s : Shape) : Prop :=
  if k=5 then 3*s 0 ≤ 8*s 2
  else (innerLeft k:ℝ)*s 0 ≤ 8*s 1 ∧ (innerBottom k:ℝ)*s 0 ≤ 8*s 2 ∧ 8*s 2 ≤ (innerTop k:ℝ)*s 0

def innerZ (k : ℕ) (s : Z3) : Bool :=
  if k=5 then decide (3*s 0 ≤ 8*s 2)
  else decide (innerLeft k*s 0 ≤ 8*s 1 ∧ innerBottom k*s 0 ≤ 8*s 2 ∧ 8*s 2 ≤ innerTop k*s 0)
theorem inner_sound {k : ℕ} {s : Z3} (h : innerZ k s) : inner k (lift3 s) := by
  unfold innerZ at h
  unfold inner lift3
  split at h
  next he =>
    rw [if_pos he]
    exact_mod_cast of_decide_eq_true h
  next he =>
    rw [if_neg he]
    exact_mod_cast of_decide_eq_true h

theorem inner_cone (k : ℕ) : Cone (inner k) := by
  constructor
  · intro x y hx hy
    by_cases h : k=5
    · simp only [inner,h,if_true,Pi.add_apply] at hx hy ⊢
      linarith
    · simp only [inner,h,if_false,Pi.add_apply] at hx hy ⊢
      exact ⟨by linarith,by linarith,by linarith⟩
  · intro r x hr hx
    by_cases h : k=5
    · simp only [inner,h,if_true,Pi.smul_apply,smul_eq_mul] at hx ⊢
      linarith only [mul_le_mul_of_nonneg_left hx hr]
    · simp only [inner,h,if_false,Pi.smul_apply,smul_eq_mul] at hx ⊢
      exact ⟨by linarith only [mul_le_mul_of_nonneg_left hx.1 hr],
        by linarith only [mul_le_mul_of_nonneg_left hx.2.1 hr],
        by linarith only [mul_le_mul_of_nonneg_left hx.2.2 hr]⟩

def a4 : Z3 := ![1024,384,384]
def b4 : Z3 := ![1024,1024,384]
def c4 : Z3 := ![1024,1024,1024]
def a5 : Z3 := ![1024,640,128]
def b5 : Z3 := ![1024,1024,128]
def c5 : Z3 := ![1024,1024,512]
def d5 : Z3 := ![1024,640,512]

theorem inner4 {s : Shape} (hs : ShapeOK s) (h : inner 5 s) :
    InTri (lift3 a4) (lift3 b4) (lift3 c4) s := by
  simp only [inner,if_true] at h
  refine ⟨(s 0-s 1)/640,(s 1-s 2)/640,(8*s 2-3*s 0)/5120,
    div_nonneg (sub_nonneg.mpr (hs.order (by decide))) (by norm_num),
    div_nonneg (sub_nonneg.mpr (hs.order (by decide))) (by norm_num),
    div_nonneg (sub_nonneg.mpr h) (by norm_num),?_⟩
  funext i
  fin_cases i <;> norm_num [lift3,a4,b4,c4] <;> ring_nf
  all_goals rfl

theorem inner5 {s : Shape} (hs : ShapeOK s) (h : inner 4 s) :
    InTri (lift3 a5) (lift3 b5) (lift3 c5) s ∨
    InTri (lift3 a5) (lift3 c5) (lift3 d5) s := by
  norm_num [inner,innerLeft,innerBottom,innerTop] at h
  let u := (8*s 1-5*s 0)/3072
  let v := (8*s 2-s 0)/3072
  let t := s 0/1024
  have hp : 0 ≤ u := div_nonneg (sub_nonneg.mpr h.1) (by norm_num)
  have hq : 0 ≤ v := div_nonneg (sub_nonneg.mpr h.2.1) (by norm_num)
  have ha : u ≤ t := by dsimp only [u,t]; linarith only [hs.order (show (0:I3) ≤ 1 by decide)]
  have hb : v ≤ t := by dsimp only [v,t]; linarith only [h.2.2]
  rcases le_total v u with e|e
  · left
    refine ⟨t-u,u-v,v,sub_nonneg.mpr ha,sub_nonneg.mpr e,hq,?_⟩
    funext i
    fin_cases i <;> norm_num [lift3,a5,b5,c5,u,v,t] <;> ring_nf
    all_goals rfl
  · right
    refine ⟨t-v,u,v-u,sub_nonneg.mpr hb,hp,sub_nonneg.mpr e,?_⟩
    funext i
    fin_cases i <;> norm_num [lift3,a5,d5,c5,u,v,t] <;> ring_nf
    all_goals rfl

def a6 : Z3 := ![1024,768,0]
def b6 : Z3 := ![1024,1024,0]
def c6 : Z3 := ![1024,1024,128]
def d6 : Z3 := ![1024,768,128]

theorem inner6 {s : Shape} (hs : ShapeOK s) (h : inner 3 s) :
    InTri (lift3 a6) (lift3 b6) (lift3 c6) s ∨
    InTri (lift3 a6) (lift3 c6) (lift3 d6) s := by
  norm_num [inner,innerLeft,innerBottom,innerTop] at h
  let u := (8*s 1-6*s 0)/2048
  let v := (8*s 2)/1024
  let t := s 0/1024
  have hp : 0 ≤ u := div_nonneg (sub_nonneg.mpr h.1) (by norm_num)
  have hq : 0 ≤ v := div_nonneg (by linarith only [h.2.1]) (by norm_num)
  have ha : u ≤ t := by dsimp only [u,t]; linarith only [hs.order (show (0:I3) ≤ 1 by decide)]
  have hb : v ≤ t := by dsimp only [v,t]; linarith only [h.2.2]
  rcases le_total v u with e|e
  · left
    refine ⟨t-u,u-v,v,sub_nonneg.mpr ha,sub_nonneg.mpr e,hq,?_⟩
    funext i
    fin_cases i <;> norm_num [lift3,a6,b6,c6,u,v,t] <;> ring_nf
    all_goals rfl
  · right
    refine ⟨t-v,u,v-u,sub_nonneg.mpr hb,hp,sub_nonneg.mpr e,?_⟩
    funext i
    fin_cases i <;> norm_num [lift3,a6,d6,c6,u,v,t] <;> ring_nf
    all_goals rfl

end
end Wave.Edge

#print axioms Wave.Edge.inner4
#print axioms Wave.Edge.inner5

#print axioms Wave.Edge.inner6
