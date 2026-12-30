import Moments
open scoped Real
namespace Wave.Mom
noncomputable section
variable {n : ℕ}

def cost (k a b u V : ℝ) :=
  k*u^4 + 6*u^2*V + 4*u*a*V*√V + b*V^2

theorem move_rad {k m u V v : ℝ} (hk : 0 < k) (hm : 0 ≤ m) (hu : m ≤ u)
    (hV : 0 ≤ V) (hv : v=V+k*(u^2-m^2)) (ht : V ≤ 3*k*m^2) :
    u*V*√V ≤ m*v*√v := by
  have hd := sub_nonneg.mpr (sq_le_sq₀ hm (hm.trans hu) |>.mpr hu)
  have hv' : 0 ≤ v := by rw [hv]; positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt hV,mul_pow,mul_pow,Real.sq_sqrt hv']
  let D := u^2-m^2
  have hD : 0 ≤ D := hd
  have he : m^2 * v^2*v - u^2*V^2*V =
      D*V^2*(3*k*m^2-V) + m^2*(3*k^2*D^2*V+k^3*D^3) := by
    rw [hv]
    dsimp [D]
    ring
  rw [← sub_nonneg,he]
  have hs := sub_nonneg.mpr ht
  positivity

theorem move_cost {k m u V v a b : ℝ} (hk : 0 < k) (hm : 0 ≤ m) (hu : m ≤ u)
    (ha : 0 ≤ a) (hb : 1 ≤ b*k) (hV : 0 ≤ V) (hv : v=V+k*(u^2-m^2))
    (ht : V ≤ 3*k*m^2) (hd : (6-2*k*b)*V ≤ 4*k*m^2) :
    cost k a b u V ≤ cost k a b m v := by
  have h := move_rad hk hm hu hV hv ht
  have hd' := sub_nonneg.mpr ((sq_le_sq₀ hm (hm.trans hu)).mpr hu)
  have hp0 := sub_nonneg.mpr hd
  have h1 : 0 ≤ k*(b*k-1)*(u^2-m^2) :=
    mul_nonneg (mul_nonneg hk.le (sub_nonneg.mpr hb)) hd'
  have h2 := mul_nonneg hd' (add_nonneg hp0 h1)
  unfold cost
  rw [hv] at h ⊢
  linarith only [h2,mul_le_mul_of_nonneg_left h ha]

def center (x : Fin n → ℝ) (s : ℝ) := fun i => x i - s
theorem center_sum (x : Fin n → ℝ) (s : ℝ) :
    (∑ i, center x s i) = (∑ i, x i)-n*s := by
  simp [center,Finset.sum_sub_distrib]
theorem center_two (x : Fin n → ℝ) (s : ℝ) :
    p2 (center x s) = p2 x - 2*s*(∑ i,x i)+n*s^2 := by
  simp only [p2,center,show ∀ t : ℝ, (t-s)^2 = t^2-2*s*t+s^2 from fun _ => by ring,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
theorem center_four (x : Fin n → ℝ) (s : ℝ) (hs : (∑ i,x i)=n*s) :
    p4 x = n*s^4 + 6*s^2*p2 (center x s)+4*s*p3 (center x s)+p4 (center x s) := by
  have he (i : Fin n) : x i ^ 4 =
      s^4+4*s^3*center x s i+6*s^2*(center x s i)^2+4*s*(center x s i)^3+(center x s i)^4 := by
    unfold center
    ring
  rw [p4]
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,center_sum,hs,sub_self,mul_zero,add_zero]
  rfl

theorem upper_at_mean {x : Fin n → ℝ} {a b u : ℝ} (hm : moment n b)
    (hn : 0 < (n:ℝ)) (hu : 0 ≤ u) (hs : (∑ i,x i)=n*u)
    (ha : 0 ≤ a) (hab : b-1/n ≤ a^2) :
    p4 x ≤ cost n a b u (p2 (center x u)) := by
  have he : (∑ i, center x u i) = 0 := by rw [center_sum,hs,sub_self]
  have hh := cubic_upper ha hn hab hm _ he
  rw [center_four x u hs,cost]
  linarith only [hm _ he,mul_le_mul_of_nonneg_left hh hu]

end
end Wave.Mom

#print axioms Wave.Mom.move_cost
#print axioms Wave.Mom.upper_at_mean
