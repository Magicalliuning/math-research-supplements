import FanAlgebra
import Mathlib.Tactic.Abel
import CentralInterval

noncomputable section
open Set
namespace SquareFan

abbrev Plane := ℝ × ℝ
def Q : Set Plane := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1

def east : Plane := (1,-1)
def north : Plane := (1,1)

lemma zero_in : (0 : Plane) ∈ Q := by
  change ((0:ℝ) ∈ Icc (-1:ℝ) 1) ∧ ((0:ℝ) ∈ Icc (-1:ℝ) 1)
  norm_num
lemma east_in : east ∈ Q := by norm_num [Q,east,Set.mem_prod,Set.mem_Icc]
lemma north_in : north ∈ Q := by norm_num [Q,north,Set.mem_prod,Set.mem_Icc]
lemma Q_neg {x : Plane} (hx : x ∈ Q) : -x ∈ Q := by
  rcases hx with ⟨⟨hx,hy⟩,⟨hz,hw⟩⟩
  change (-1 ≤ -x.1 ∧ -x.1 ≤ 1) ∧ (-1 ≤ -x.2 ∧ -x.2 ≤ 1)
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

def blend (x a b : Plane) (u v w : ℝ) : Plane := u • b + v • a + w • x

lemma blend_in {x a b : Plane} {u v w : ℝ} (hx : x ∈ Q) (ha : a ∈ Q) (hb : b ∈ Q)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : u+v+w=1) :
    blend x a b u v w ∈ Q := by
  have h {p q r : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1)
      (hq : q ∈ Icc (-1 : ℝ) 1) (hr : r ∈ Icc (-1 : ℝ) 1) :
      u*p+v*q+w*r ∈ Icc (-1 : ℝ) 1 := by
    constructor
    · linarith only [hs,mul_le_mul_of_nonneg_left hp.1 hu,
        mul_le_mul_of_nonneg_left hq.1 hv,mul_le_mul_of_nonneg_left hr.1 hw]
    · linarith only [hs,mul_le_mul_of_nonneg_left hp.2 hu,
        mul_le_mul_of_nonneg_left hq.2 hv,mul_le_mul_of_nonneg_left hr.2 hw]
  exact ⟨h hb.1 ha.1 hx.1,h hb.2 ha.2 hx.2⟩

def Test (x : Plane) (g : Plane → ℝ) (m : ℝ) : Prop :=
  ∀ y ∈ Q, ∀ z ∈ Q, ∀ t ∈ Q, y+z+t=x → 3*m ≤ g y + g z + g t

lemma cyclic_sum (x p q r : Plane) (u v w : ℝ) (hs : u+v+w=1) :
    blend x p (-q) u v w + blend x q (-r) w u v + blend x r (-p) v w u = x := by
  have h := congrArg (fun k : ℝ => k • x) hs
  simp only [add_smul,one_smul] at h
  unfold blend
  simp only [smul_neg]
  calc
    _ = u • x + v • x + w • x := by abel
    _ = x := h

lemma four_sum (x p q : Plane) (a b c d : ℝ) (hs : a+b+c+d=1) :
    blend x (-q) p (a+c) d b + blend x q (-p) c (b+d) a +
      blend x (-q) (-p) a b (c+d) = x := by
  have h := congrArg (fun k : ℝ => k • x) hs
  simp only [add_smul,one_smul] at h
  unfold blend
  simp only [smul_neg,add_smul]
  calc
    _ = a • x + b • x + c • x + d • x := by abel
    _ = x := h

end SquareFan
