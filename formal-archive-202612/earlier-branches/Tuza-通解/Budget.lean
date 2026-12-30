import Exchange

namespace TuzaExchange

/-- o counts all odd cycles. z counts roots with two transfer slots
opposite full roots. In an odd cycle of length 2r+1 exactly r-1 such
roots are counted. 'reserved' counts their union with odd-cycle leaves. -/
theorem combined_charge (t p e k u l c z o reserved extra : ℤ)
    (unionCount : reserved = z + o)
    (exceptional : 2*extra ≤ o)
    (cover : t+p+3*e ≤ 3*k+u+3*c+l-reserved+extra) :
    2*(t+p+3*e)+2*z+o ≤ 2*(3*k+u+l+3*c) := by omega

theorem transfer (j i l c s o : ℤ)
    (slots : 2*j-i+c ≤ l+s) (indep : s ≤ 2*c+o) :
    4*j ≤ 2*i+2*l+2*c+2*o := by omega

theorem no_odd_parameter (t p e k u l c z o j i : ℤ)
    (T : 4*j ≤ 2*i+2*l+2*c+2*o)
    (F : 2*(t+p+3*e)+2*z+o ≤ 2*(3*k+u+l+3*c))
    (dist : o ≤ z) :
    2*(t+p+3*e)+6*j ≤ 6*k+2*u+5*l+9*c+3*i := by omega

/-- Old upstream cover bounds are assumptions. No six-face input. -/
theorem no_six_face (t k a p w e h y L b j u l c i o z : ℤ)
    (R : t+p+3*e ≤ 3*k+h+y)
    (P : t+L+h+b+3*e ≤ 3*k+j)
    (M : t+2*a+p+j+c ≤ 4*k+6*e)
    (single : L ≤ y)
    (G : t+a+u ≤ 3*k)
    (part : a+p+w+e = k)
    (D : l ≤ u+w+2*e+c)
    (C : 32*t+32*h+36*y+8*i < 48*k+48*a+48*p+4*L+3*b+9*j+24*u)
    (T : 4*j ≤ 2*i+2*l+2*c+2*o)
    (F : 2*(t+p+3*e)+2*z+o ≤ 2*(3*k+u+l+3*c))
    (nonneg : 0 ≤ i) (hinges : j ≤ b) :
    751*t+456*e+43*i+3*c+8*(z-o)+16 ≤ 2000*k := by
  let d := 48*k+48*a+48*p+4*L+3*b+9*j+24*u - (32*t+32*h+36*y+8*i)
  have hd : 1 ≤ d := by dsimp [d]; omega
  have hh : d + (b-j) = 4*(12*k+12*a+12*p+L+b+2*j+6*u-(8*t+8*h+9*y+2*i)) := by
    dsimp [d]
    omega
  have hr : 1 ≤ 12*k+12*a+12*p+L+b+2*j+6*u-(8*t+8*h+9*y+2*i) := by omega
  have hm : 188 ≤ 83*d+35*(b-j) := by omega
  have sum : 9012*t+5472*e+520*i+35*(b-j)+83*d+36*c+96*z-96*o ≤ 24000*k := by
    dsimp [d]
    linear_combination 2940*R + 284*P + 708*M + 48*single + 2328*G +
      240*part + 240*D + 72*T + 48*F
  omega

/-- The extra hypothesis S uses Song. -/
theorem with_six_face (t k a p w e h y L b j u l c i o z : ℤ)
    (R : t+p+3*e ≤ 3*k+h+y)
    (P : t+L+h+b+3*e ≤ 3*k+j)
    (M : t+2*a+p+j+c ≤ 4*k+6*e)
    (G : t+a+u ≤ 3*k)
    (part : a+p+w+e = k)
    (C' : 8*t+8*h+9*y+2*i < 12*k+12*a+12*p+L+b+2*j+6*u)
    (T : 4*j ≤ 2*i+2*l+2*c+2*o)
    (F : 2*(t+p+3*e)+2*z+o ≤ 2*(3*k+u+l+3*c))
    (S : t+a+l ≤ 3*k+2*e+c) :
    305*t+180*e+18*i+4*w+c+4*z-2*o+11 ≤ 812*k := by
  have hc : 8*t+8*h+9*y+2*i+1 ≤ 12*k+12*a+12*p+L+b+2*j+6*u := by omega
  linear_combination 99*R + 11*P + 25*M + 70*G + 4*part + 11*hc + 2*T + 2*F + 8*S

/-- The earlier relaxation's F slack is constant while it requires
a linearly growing odd-cycle surcharge. This is not a graph example. -/
theorem old_barrier (n z o : ℤ) (pos : 2 ≤ n) (dist : o ≤ z)
    (T : 4*(39*n) ≤ 2*(63*n+2)+2*(12*n)+2*o)
    (F : 2*((812*n-4)+(253*n-1)+3)+2*z+o ≤
      2*(3*(305*n)+51*n+(63*n+2)+3*(12*n))) :
    False := by omega

end TuzaExchange

namespace TuzaExchange

/-- Homogeneous certificate. With all four rows tight and zero error
variables, 2*t ≤ 5*k follows without any fixed cycle length. -/
theorem no_limit (t k a p u l j w : ℤ)
    (g : t+a+u = 3*k) (part : a+p+w=k)
    (m : t+2*a+p+j=4*k) (d : l ≤ u+w)
    (tr : 2*j=l) (f : t+p=3*k+u+l)
    (uj : 0 ≤ u) :
    2*t ≤ 5*k := by omega

end TuzaExchange
