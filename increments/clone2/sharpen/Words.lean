import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Correlated charges on the two diagonal classes. Use the real inner
product also for complex spaces, by restriction of scalars. -/
noncomputable section
namespace Clone2.Signed
open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def sqn (v : H) : ℝ := ⟪v,v⟫
theorem positive (v : H) : 0 ≤ sqn v := by
  rw [sqn, real_inner_self_eq_norm_sq]
  exact sq_nonneg _

theorem apart (u v : H) :
    sqn (u-v) = sqn u + sqn v - 2*⟪u,v⟫ := by
  rw [sqn,sqn,sqn,inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm v u]
  ring

theorem young (u v : H) {p : ℝ} (h : 0 < p) (k : ℝ) :
    2*k*⟪u,v⟫ ≤ p*sqn v + (k^2/p)*sqn u := by
  have a := positive (p • v - k • u)
  rw [apart,sqn,sqn,real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left,real_inner_smul_right,real_inner_comm u v] at a
  unfold sqn
  field_simp
  linarith only [a]

theorem path (x y z w : H) :
    (77184/100)*sqn (x-w) ≤
    8470*sqn (x-y) + 1137*sqn (y-z) + 3360*sqn (z-w) := by
  let k : ℝ := 77184/100
  have h₁ := young (x-w) (x-y) (by norm_num : (0:ℝ) < 8470) k
  have h₂ := young (x-w) (y-z) (by norm_num : (0:ℝ) < 1137) k
  have h₃ := young (x-w) (z-w) (by norm_num : (0:ℝ) < 3360) k
  have e : ⟪x-w,x-y⟫ + ⟪x-w,y-z⟫ + ⟪x-w,z-w⟫ = sqn (x-w) := by
    rw [← inner_add_right, ← inner_add_right, sub_add_sub_cancel, sub_add_sub_cancel]
    rfl
  unfold k at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃,e,positive (x-w)]

theorem opposite (g x y : H) {a r : ℝ} (hg : sqn g = a) (hx : sqn x = a)
    (hy : sqn y = a) (h1 : ⟪g,x⟫ = r) (h2 : ⟪g,y⟫ = r) :
    4*(9/125)*r - 2*(9/125)^2*a ≤ a + ⟪x,y⟫ := by
  have h := positive (x+y-(18/125 : ℝ) • g)
  rw [apart,sqn,sqn,inner_add_left,inner_add_right,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,inner_add_left,
    real_inner_comm g x,real_inner_comm g y,real_inner_comm x y] at h
  unfold sqn at hg hx hy
  linarith only [h,hg,hx,hy,h1,h2]

structure Flip (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  op : H →ₗ[ℝ] H
  inv : ∀ x, op (op x) = x
  adj : ∀ x y, ⟪op x,y⟫ = ⟪x,op y⟫

theorem Flip.iso (U : Flip H) (x y : H) : ⟪U.op x,U.op y⟫ = ⟪x,y⟫ := by
  rw [U.adj,U.inv]

theorem Flip.norm (U : Flip H) (x : H) : sqn (U.op x) = sqn x := U.iso x x

def loss0 (a p q r t u : ℝ) :=
  8470*(a-p)+3360*(a-q)+1137*(a-r)+1720*(a+t)+960*(a+u)

theorem path_charge (g x y z w h k l : H) {a : ℝ}
    (hg : sqn g = a) (hx : sqn x = a) (hy : sqn y = a)
    (hz : sqn z = a) (hw : sqn w = a) (hh : sqn h = a) (hk : sqn k = a)
    (hl : sqn l = a) (h1 : ⟪g,h⟫ = ⟪x,w⟫)
    (h2 : ⟪g,k⟫ = ⟪x,w⟫) (h3 : ⟪g,l⟫ = ⟪x,w⟫) :
    741*a ≤ loss0 a ⟪x,y⟫ ⟪z,w⟫ ⟪y,z⟫ ⟪h,k⟫ ⟪h,l⟫ := by
  have p := path x y z w
  simp only [apart,hx,hy,hz,hw] at p
  have s := opposite g h k hg hh hk h1 h2
  have t := opposite g h l hg hh hl h1 h3
  have hn : 0 ≤ a := hg ▸ positive g
  unfold loss0
  linarith only [p,s,t,hn]

/-- The axis equality is imposed after symmetrizing the vector Gram data. -/
theorem charge00 (g : H) (X Y Z A B C : Flip H)
    (hs : ⟪Y.op g,B.op g⟫ = ⟪Z.op g,C.op g⟫) :
    741*sqn g ≤ loss0 (sqn g)
      ⟪g,Z.op (B.op (X.op g))⟫ ⟪g,A.op (Y.op (C.op g))⟫
      ⟪g,X.op (B.op (Y.op (A.op g)))⟫ ⟪g,Z.op (C.op (Y.op (B.op g)))⟫
      ⟪g,Z.op (C.op (Z.op (C.op g)))⟫ := by
  have h := path_charge g (Z.op g) (B.op (X.op g)) (Y.op (A.op g)) (C.op g)
    (C.op (Z.op g)) (Y.op (B.op g)) (Z.op (C.op g))
    rfl (Z.norm _) (by rw [B.norm,X.norm]) (by rw [Y.norm,A.norm]) (C.norm _)
    (by rw [C.norm,Z.norm]) (by rw [Y.norm,B.norm]) (by rw [Z.norm,C.norm])
    (by rw [← C.adj,real_inner_comm]) (by rw [← Y.adj,hs]) (by rw [← Z.adj])
  simp only [Flip.adj] at h
  exact h

end Clone2.Signed
