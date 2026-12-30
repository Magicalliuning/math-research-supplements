import BallAtoms
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Contact
open Wave.Witness Wave.Edge
noncomputable section

theorem add_block (a b c h k l u w f a' b' c' h' k' l' u' w' f' : ℝ) :
    block a b c h k l u w f + block a' b' c' h' k' l' u' w' f' =
    block (a+a') (b+b') (c+c') (h+h') (k+k') (l+l') (u+u') (w+w') (f+f') := by
  ext ⟨i,j⟩ p
  rcases index3 i with rfl|rfl|rfl <;> rcases index3 j with rfl|rfl|rfl <;>
    simp [block,triples,indices] <;> split_ifs <;> ring

theorem filler {u w f : ℝ} (hu : 0≤u) (hw : 0≤w) (hf : 0≤f) :
    Sep (block 0 0 0 0 0 0 u w f) := by
  let D : Idx → ℝ := fun i => triples 0 0 0 u w f i.1 i.2
  have hn (i : Idx) : 0 ≤ D i := by
    rcases i with ⟨a,b⟩
    rcases index3 a with rfl|rfl|rfl <;> rcases index3 b with rfl|rfl|rfl <;>
      simp [triples,D,hu,hw,hf,indices]
  have hz (i j : I3) : triples 0 0 0 0 0 0 i j = 0 := by
    rcases index3 i with rfl|rfl|rfl <;> rcases index3 j with rfl|rfl|rfl <;> rfl
  have eq : block 0 0 0 0 0 0 u w f =
      ∑ i : Idx, D i • Short.cell i.1 i.2 1 := by
    ext p q
    simp [block,hz,Matrix.sum_apply,Short.cell,single_apply,Complex.real_smul,
      ite_and,D,eq_comm (a:=p)]
  rw [eq]
  exact Cube.sep_sum _ _ fun i _ => Sep.scale (hn i) (Short.one_cell _ _ (by norm_num)).separable

theorem two_columns {a b c h k l u w f i j s t m : ℝ}
    (ha : i^2+s^2=a) (hb : j^2+t^2=b) (hc : m^2=c)
    (hh : i*j+s*t=h) (hk : i*m=k) (hl : j*m=l)
    (hu : a+b ≤ 2*u) (hw : |k| ≤ w) (hf : |l| ≤ f) :
    Sep (block a b c h k l u w f) := by
  have bound (x y : ℝ) : 2*|x*y| ≤ x^2+y^2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
  have U : 0 ≤ u-(|i*j|+|s*t|) := by linarith only [hu,ha,hb,bound i j,bound s t]
  have H := Sep.add (Sep.add (column_sep i j m) (column_sep s t 0))
    (filler U (sub_nonneg.mpr hw) (sub_nonneg.mpr hf))
  rw [add_block,add_block] at H
  simpa only [ha,hb,hc,hh,hk,hl,mul_zero,zero_pow (by decide : (2:ℕ)≠0),
    abs_zero,add_zero,add_sub_cancel] using H

/-- The last pivot uses all of column 2. The remainder on 0,1 is rank at most
    one, since the two-by-two remainder kills the vector (x,y) with x nonzero. -/
theorem split_columns {a b c h k l u w f x y z : ℝ}
    (hx : x ≠ 0) (hc : 0<c) (hm : l^2 ≤ b*c)
    (h0 : a*x+h*y+k*z=0) (h1 : h*x+b*y+l*z=0) (h2 : k*x+l*y+c*z=0)
    (hu : a+b ≤ 2*u) (hw : |k| ≤ w) (hf : |l| ≤ f) :
    Sep (block a b c h k l u w f) := by
  let m := √c
  let i := k/m
  let j := l/m
  let t := √(b-j^2)
  let s := -(t*y)/x
  have hm0 : 0 < m := Real.sqrt_pos.mpr hc
  have hm2 : m^2=c := Real.sq_sqrt hc.le
  have hi : i*m=k := div_mul_cancel₀ _ hm0.ne'
  have hj : j*m=l := div_mul_cancel₀ _ hm0.ne'
  have ht : t^2=b-j^2 := by
    apply Real.sq_sqrt
    rw [sub_nonneg]
    unfold j
    rw [div_pow,hm2,div_le_iff₀ hc]
    exact hm
  have he : i*x+j*y+m*z=0 := by
    apply mul_left_cancel₀ hm0.ne'
    linear_combination h2 + x*hi + y*hj + z*hm2
  have hs : s*x+t*y=0 := by rw [show s*x=-(t*y) from div_mul_cancel₀ _ hx]; ring
  have hb : j^2+t^2=b := by linarith only [ht]
  have hh : i*j+s*t=h := by
    apply mul_right_cancel₀ hx
    linear_combination j*he+t*hs-h1-y*hb-z*hj
  have ha : i^2+s^2=a := by
    apply mul_right_cancel₀ hx
    linear_combination i*he+s*hs-h0-y*hh-z*hi
  exact two_columns ha hb hm2 hh hi hj hu hw hf

end
end Wave.Contact
#print axioms Wave.Contact.filler
#print axioms Wave.Contact.two_columns
#print axioms Wave.Contact.split_columns

