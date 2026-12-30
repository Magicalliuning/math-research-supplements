import Mathlib
namespace LogSeries

theorem det (A B D q h : ℝ) (h₀ : q=1-h) :
    (q*A-h*D)*(q*B-h*D)-h*D^2 = q*(A*B-h*(A+D)*(B+D)) := by
  rw [h₀]; ring

theorem base (c f s h L Z T R : ℝ) (hL : L=s+c+f-h) (hZ : Z=L+c*f) :
    ((s+c*(1+T))*(s+f*(1+R))-h*s)*L^2-s*(L+c*T)*(L+f*R)*Z =
    c*f*(((1+T)*(1+R)-s)*L^2-s*(c*T+f*R)*L-s*T*R*Z) := by
  rw [hZ,hL]; ring

theorem cut (V T R : ℝ) (ht : T ≤ V) (hr : R ≤ V) :
    V*((1+T)*(1+R)-(1+V)) ≤ (1+V)*T*R := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hr)]

theorem core (c f V h L : ℝ) (hL : L=1+V+c+f-h) :
    L^2-(c+f)*L-V*(L+c*f)=(1-h)*L-V*c*f := by
  rw [hL]; ring

theorem first (s c f h : ℝ) :
    s*(1+c)*(s+c+f-h)-(s+c-h)*(s*(1+c)+f-h)
      =f*((s-1)*c+h)+h*(s+c-h) := by ring

theorem diff (s c f h T L Y P : ℝ)
    (hL : L=s+c+f-h) (hY : Y=s*(1+f)+c-h) (hP : P=(s+c*(1+T))*(1+f)-h) :
    c*Y*P-L*((P+h)*Y-(Y-c+h)*P)
      =c*(s-1)*f*P+h*c*(f+(1+f)*T)*L := by
  rw [hP,hY,hL]; ring

theorem slack (x y h w : ℝ) :
    h*((x-w)*(y-w))-w^2 =
    h*x*y-w*(x+y)+(1-h)*w*(x+y-w) := by ring

theorem cap (p l x y w m r : ℝ) :
    p^2*x+l^2*y-w*(p^2+l^2+2*p*l*r)-(l*y-p*m)^2 =
    (x-w-m^2)*p^2+2*p*l*(y*m-w*r)+l^2*(y*(1-y)-w) := by ring

theorem minorant (p t A B C : ℝ) (hp : 0 ≤ p) (ht : p ≤ t)
    (hb : 0 ≤ B) (hc : 0 ≤ C) (hm : 0 ≤ A*t^2+B*t+C) :
    0 ≤ A*p^2+B*p+C := by
  by_cases ha : 0 ≤ A
  · positivity
  · have nt : A ≤ 0 := le_of_not_ge ha
    rcases (hp.trans ht).eq_or_lt with hz | hz
    · have h0 : p = 0 := by linarith
      rw [h0]; simpa using hc
    apply le_of_mul_le_mul_left _ hz
    nlinarith only [mul_nonneg hp hm,mul_nonneg hc (sub_nonneg.mpr ht),
      mul_nonneg (mul_nonneg (neg_nonneg.mpr nt) hp)
        (mul_nonneg (hp.trans ht) (sub_nonneg.mpr ht))]

theorem payment (p l x y w a b R r : ℝ) :
    p^2*(a+x*(R+a+b)+(1-y)*(r^2-1)*a)
    + l^2*(b+y*(R+a+b)+(1-x)*(r^2-1)*b)
    - (p^2+l^2+2*p*l*r)*(y*a+x*b+w*R) =
    R*(p^2*x+l^2*y-w*(p^2+l^2+2*p*l*r))+
      p*a*(p*((1-y)*r^2+x)-2*r*l*y)+l*b*(l*((1-x)*r^2+y)-2*r*p*x) := by ring

theorem square (R d v : ℝ) (hr : 0 < R) : 0 ≤ R*d^2+v^2/R-2*d*v := by
  apply le_of_mul_le_mul_left _ hr
  field_simp
  nlinarith only [sq_nonneg (R*d-v)]

#print axioms det
#print axioms base
#print axioms cut
#print axioms core
#print axioms first
#print axioms diff
#print axioms slack
#print axioms cap
#print axioms minorant
#print axioms payment
#print axioms square
end LogSeries
