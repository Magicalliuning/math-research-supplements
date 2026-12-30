import SupportSample

/-! Three weak steps with an explicit additive error budget. -/
noncomputable section
namespace V13.Separation
variable {A B R T U : E} {ε : ℝ}

theorem sameStep (A : E) (nn : 0 ≤ ε) : weakEdge A A ε := by
  rwa [weakEdge,real_inner_self_eq_norm_sq,sub_self]

def limit (X T u : E) (ε a b c q : ℝ) :=
  -inner ℝ u T ≤ a*‖X‖^2-b*inner ℝ u X+c*‖u‖^2+q*ε

theorem recur {a b c q a' b' c' : ℝ} (lam : ℝ) (step : weakEdge A B ε)
    (L : 0 < lam) (prev : limit B T U ε a b c q) (lt : a < lam)
    (e1 : 4*(lam-a)*a' = lam^2)
    (e2 : 4*(lam-a)*b' = 2*lam*b)
    (e3 : 4*(lam-a)*(c'-c) = b^2) :
    limit A T U ε a' b' c' (q+lam) := by
  have pos := mul_pos (show (0:ℝ) < 4 by norm_num) (sub_pos.mpr lt)
  have Q := quad B (lam • A - b • U) (lam-a)
  rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,norm_sub_sq_real (lam • A) (b • U),
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow |lam|,mul_pow |b|,
    sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right,real_inner_comm U A] at Q
  rw [weakEdge,real_inner_comm A B] at step
  apply le_trans (show -inner ℝ U T ≤ _ from prev)
  apply (mul_le_mul_iff_right₀ pos).mp
  linarith only [Q,mul_le_mul_of_nonneg_left step (mul_pos pos L).le,
    congrArg (fun z => z * ‖A‖^2) e1,congrArg (fun z => z * inner ℝ U A) e2,
    congrArg (fun z => z * ‖U‖^2) e3]

def walk3 (R T : E) (ε : ℝ) :=
  ∃ A B : E, weakEdge R A ε ∧ weakEdge A B ε ∧ weakEdge B T ε

theorem reach3 {x y z a b c d e f g h i : ℝ} (w : walk3 R T ε)
    (u : E) (xp : 0 < x) (yp : 0 < y) (zp : 0 < z)
    (ay : a < y) (dz : d < z)
    (x1 : 4*(x-0)*a = x^2) (x2 : 4*(x-0)*b = 2*x*1) (x3 : 4*(x-0)*(c-0)=1^2)
    (y1 : 4*(y-a)*d = y^2) (y2 : 4*(y-a)*e = 2*y*b) (y3 : 4*(y-a)*(f-c)=b^2)
    (z1 : 4*(z-d)*g = z^2) (z2 : 4*(z-d)*h = 2*z*e) (z3 : 4*(z-d)*(i-f)=e^2) :
    -inner ℝ u T ≤ g*‖R‖^2-h*inner ℝ u R+i*‖u‖^2+(0+x+y+z)*ε := by
  obtain ⟨A,B,s1,s2,s3⟩ := w
  have start : limit T T u ε 0 1 0 0 := by simp [limit]
  have t1 := recur x s3 xp start xp x1 x2 x3
  have t2 := recur y s2 yp t1 ay y1 y2 y3
  exact recur z s1 zp t2 dz z1 z2 z3

theorem step3 (a : weakEdge R T ε) (nn : 0 ≤ ε) : walk3 R T ε :=
  ⟨R,R,sameStep R nn,sameStep R nn,a⟩

end V13.Separation
#print axioms V13.Separation.recur
#print axioms V13.Separation.reach3
