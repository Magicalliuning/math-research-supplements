import ScreenInteger

/-! Exact radii for products and planar determinants on independent
coordinate rectangles. Equality at the edges is included. -/
open V13.Screen
namespace V13.Wide

def extent (p r : IP) := |p.1| * r.1+|p.2| * r.2
def prodRad (r s : IP) := r.1*s.1+r.2*s.2
def detRad (p q r s : IP) :=
  extent (q.2,q.1) r + extent (p.2,p.1) s + prodRad r (s.2,s.1)
def areaRad (p q h r s t : IP) :=
  detRad p q r s + detRad q h s t + detRad h p t r

noncomputable section

def fits (x : Plan) (r : IP) := |x.1| ≤ (r.1:ℝ) ∧ |x.2| ≤ (r.2:ℝ)

theorem addCost {x y a b : ℝ} (h : |x| ≤ a) (k : |y| ≤ b) :
    |x+y| ≤ a+b := (abs_add_le _ _).trans (add_le_add h k)
theorem subCost {x y a b : ℝ} (h : |x| ≤ a) (k : |y| ≤ b) :
    |x-y| ≤ a+b := by rw [sub_eq_add_neg];exact addCost h (by rwa [abs_neg])
theorem mulCost {x y a b : ℝ} (h : |x| ≤ a) (k : |y| ≤ b) :
    |x*y| ≤ a*b := by
  rw [abs_mul];exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)

variable {x y z : Plan} {p q h r s t : IP}

theorem fits.sub (a : fits x r) (b : fits y s) : fits (x-y) (r+s) := by
  simp only [fits,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,Int.cast_add]
  exact ⟨subCost a.1 b.1,subCost a.2 b.2⟩

theorem dotCost (a : fits x r) (b : fits y s) : |dot x y| ≤ (prodRad r s:ℝ) := by
  simp only [dot,prodRad,Int.cast_add,Int.cast_mul]
  exact addCost (mulCost a.1 b.1) (mulCost a.2 b.2)

theorem extCost (p : IP) (a : fits x r) : |dot (embed p) x| ≤ (extent p r:ℝ) := by
  simp only [dot,embed,extent,Int.cast_add,Int.cast_mul,Int.cast_abs]
  exact addCost (mulCost le_rfl a.1) (mulCost le_rfl a.2)

theorem crossCost (a : fits x r) (b : fits y s) :
    |cross x y| ≤ (prodRad r (s.2,s.1):ℝ) := by
  simp only [cross,prodRad,Int.cast_add,Int.cast_mul]
  exact subCost (mulCost a.1 b.2) (mulCost a.2 b.1)

theorem mix (p : IP) (a : fits x r) :
    |cross x (embed p)| ≤ (extent (p.2,p.1) r:ℝ) := by
  simp only [cross,embed,extent,Int.cast_add,Int.cast_mul,Int.cast_abs]
  rw [mul_comm x.1,mul_comm x.2]
  exact subCost (mulCost le_rfl a.1) (mulCost le_rfl a.2)

theorem detAlter (p q : IP) (x y : Plan) :
    cross (embed p+x) (embed q+y) - detI p q =
      (cross x (embed q)+cross (embed p) y) + cross x y := by
  simp only [detI,embed,cross,Prod.fst_add,Prod.snd_add,Int.cast_sub,Int.cast_mul]
  ring

theorem detCost (p q : IP) (a : fits x r) (b : fits y s) :
    |cross (embed p+x) (embed q+y) - detI p q| ≤ (detRad p q r s:ℝ) := by
  rw [detAlter,detRad,Int.cast_add,Int.cast_add]
  refine addCost (addCost (mix q a) ?_) (crossCost a b)
  rw [crossSwap y (embed p),abs_neg]
  exact mix p b

theorem turnCost (p q h : IP) (a : fits x r) (b : fits y s) (c : fits z t) :
    |area (embed p+x) (embed q+y) (embed h+z) - turnI p q h| ≤ (areaRad p q h r s t:ℝ) := by
  unfold area areaRad turnI
  simp only [Int.cast_add]
  rw [add_sub_add_comm,add_sub_add_comm]
  exact addCost (addCost (detCost p q a b) (detCost q h b c)) (detCost h p c a)

end
end V13.Wide
#print axioms V13.Wide.detCost
#print axioms V13.Wide.turnCost
