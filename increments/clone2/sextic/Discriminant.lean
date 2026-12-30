import sextic.Spectral

noncomputable section
namespace Clone2.Sextic
open Finset

variable {I : Type} [Fintype I]

def vand (x y z : ℝ) := (x-y)*(y-z)*(z-x)

def triples (v t : I → ℝ) :=
  ∑ i, ∑ j, ∑ k, v i * v j * v k * vand (t i) (t j) (t k)^2

theorem van_terms (u v w x y z : ℝ) :
    u*v*w*vand x y z^2 =
      (1:ℝ)*((u*x^0)*((v*y^2)*(w*z^4))) +
      (-2:ℝ)*((u*x^0)*((v*y^3)*(w*z^3))) +
      (-2:ℝ)*((u*x^1)*((v*y^1)*(w*z^4))) +
      (2:ℝ)*((u*x^1)*((v*y^3)*(w*z^2))) +
      (2:ℝ)*((u*x^2)*((v*y^1)*(w*z^3))) +
      (-6:ℝ)*((u*x^2)*((v*y^2)*(w*z^2))) +
      (1:ℝ)*((u*x^0)*((v*y^4)*(w*z^2))) +
      (2:ℝ)*((u*x^1)*((v*y^2)*(w*z^3))) +
      (-2:ℝ)*((u*x^1)*((v*y^4)*(w*z^1))) +
      (2:ℝ)*((u*x^2)*((v*y^3)*(w*z^1))) +
      (1:ℝ)*((u*x^2)*((v*y^0)*(w*z^4))) +
      (-2:ℝ)*((u*x^3)*((v*y^0)*(w*z^3))) +
      (2:ℝ)*((u*x^3)*((v*y^1)*(w*z^2))) +
      (1:ℝ)*((u*x^2)*((v*y^4)*(w*z^0))) +
      (2:ℝ)*((u*x^3)*((v*y^2)*(w*z^1))) +
      (-2:ℝ)*((u*x^3)*((v*y^3)*(w*z^0))) +
      (1:ℝ)*((u*x^4)*((v*y^0)*(w*z^2))) +
      (-2:ℝ)*((u*x^4)*((v*y^1)*(w*z^1))) +
      (1:ℝ)*((u*x^4)*((v*y^2)*(w*z^0))) := by
  unfold vand
  ring

theorem triple_identity (v t : I → ℝ) :
    triples v t = 6*(mom v t 0*(mom v t 2*mom v t 4-mom v t 3^2)
      -(mom v t 1^2*mom v t 4-2*mom v t 1*mom v t 2*mom v t 3+mom v t 2^3)) := by
  simp only [triples,van_terms,sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,mom]
  ring

def actual (B : ℝ) (u t : I → ℝ) := B - ∑ i,u i/t i
def invW (u t : I → ℝ) (i : I) := u i / t i

theorem shifted (u : I → ℝ) {t : I → ℝ} (ht : ∀ i, 0 < t i) (n : ℕ) :
    mom (invW u t) t (n+1) = mom u t n := by
  apply Finset.sum_congr rfl
  intro i _
  have hn := (ht i).ne'
  rw [invW,pow_succ',← mul_assoc,div_mul_cancel₀ _ hn]

theorem third (B : ℝ) (u : I → ℝ) {t : I → ℝ} (ht : ∀ i, 0 < t i) :
    triples (invW u t) t =
      6*((data B u t).numerator - (data B u t).det * actual B u t) := by
  rw [triple_identity,shifted u ht 3,shifted u ht 2,shifted u ht 1,shifted u ht 0]
  have h : mom (invW u t) t 0 = ∑ i,u i/t i := by simp [mom,invW]
  rw [h,actual]
  simp only [Data.numerator, Data.det,data]
  ring

theorem gain {B : ℝ} {u t : I → ℝ} (ht : ∀ i, 0 < t i)
    (hd : 0 < (data B u t).det) :
    0 < actual B u t ↔ triples (invW u t) t < 6*(data B u t).numerator := by
  rw [third B u ht]
  constructor
  · intro h
    linarith only [mul_pos hd h]
  · intro h
    exact pos_of_mul_pos_right (by linarith only [h] :
      0 < (data B u t).det*actual B u t) hd.le

theorem residual_identity {B : ℝ} {u t : I → ℝ}
    (ht : ∀ i, 0 < t i) (a b : ℝ) :
    (data B u t).cost a b - actual B u t =
      ∑ i, u i/t i * (1-t i*(a+b*t i))^2 := by
  rw [eval,actual]
  have hh (i : I) : u i/t i*(1-t i*(a+b*t i))^2 =
      u i*(t i*(a+b*t i)^2-2*(a+b*t i))+u i/t i := by
    have hi := (ht i).ne'
    field_simp
    ring
  simp only [hh,Finset.sum_add_distrib]
  ring

theorem bound {B : ℝ} {u t : I → ℝ} (hu : ∀ i, 0 ≤ u i) (ht : ∀ i, 0 < t i)
    (a b : ℝ) : actual B u t ≤ (data B u t).cost a b := by
  rw [← sub_nonneg,residual_identity ht]
  exact sum_nonneg fun i _ => mul_nonneg (div_nonneg (hu i) (ht i).le) (sq_nonneg _)

end Clone2.Sextic
