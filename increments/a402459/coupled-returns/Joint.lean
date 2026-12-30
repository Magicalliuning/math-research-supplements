import Coincide
import HalfReturn

namespace HalfRepeat
open TernaryGap

theorem even_den {n X : ℕ} {D a b : ℤ} (f : Data n X D a b) : 2∣D := by
  have := sq4 D
  have := f.norm
  by_contra hh
  have := sq8 hh
  omega

theorem joint_ne {x y n t : ℕ} {D a b E p : ℤ} (f : Data n (x^2) D a b)
    (hn : 3≤n) (ht : 0<t) (hw : (3^n)^2≤3*x^2)
    (hs : 2*y^2+1=2*x^2+(3^n)^2) (hc : Legal n (x^2))
    (hy : D*y=b*3^n+a) (he : Near y t E p) : E*a≠D*p := by
  have hD := f.pos
  have hh := shape f hn hw
  have hp : 0<E := by have := three_le ht; rcases he.1 with h|h <;> omega
  by_cases hl : 3*t+2≤n
  · have h0 : 9*((3:ℤ)^t)^3 ∣ D*y-a := by
      rw [hy,add_sub_cancel_right]
      apply dvd_mul_of_dvd_right
      rw [←pow_mul,mul_comm t 3,show (9:ℤ)*3^(3*t)=3^(3*t+2) by rw [pow_add];ring]
      exact pow_dvd_pow _ hl
    rw [←pow_mul, mul_comm n 2] at hs
    have h1 := determinant ht (by omega : 3*t+2≤2*n) hs (fun i hi => hc i (by omega))
      he (even_den f) f.unit h0
    intro hz
    rw [hz,sub_self,abs_zero] at h1
    exact (by positivity : 0<2*((3:ℤ)^t)^3).not_ge h1
  intro hz
  by_cases hearly : n+2≤3*t
  · exact early_level f hh hy he hp hz hearly
  have h0 : D∣b*3^n+a := ⟨y,hy.symm⟩
  have hd : D∣E*b := by
    apply cancel (j:=n) f.unit
    exact ⟨E*y-p,by linear_combination -E*hy-hz⟩
  by_cases h : n=3*t
  · exact equal_level f hh h0 he.1 hd h
  exact neighboring f hh h0 he.1 hd (by omega)

theorem near_precision {n t y : ℕ} {E p : ℤ}
    (ht : 0<t) (he : Near y t E p) (hlo : 1<y) (hhi : y<3^n) : 2*t≤n := by
  have hu := three_le ht
  have hb : (3:ℤ)^t-1≤E ∧ E≤3^t+1 := by rcases he.1 with h|h <;> omega
  have he' : 0<E := by omega
  have hp := he.2.1
  rw [abs_lt] at hp
  have h1 : 2≤(y:ℤ) := by omega
  have h2 : (y:ℤ)+1≤3^n := by exact_mod_cast hhi
  have hv : 0<E*y-p := by linarith only [mul_le_mul_of_nonneg_left h1 he'.le,hb.1,hp.2,hu]
  have h3 := Int.le_of_dvd hv he.2.2
  have h4 : (3:ℤ)^(t*3)<3^(t+n+1) := by
    rw [pow_mul 3 t 3,pow_succ 3 (t+n),pow_add 3 t n]
    linarith only [h3, mul_le_mul_of_nonneg_left h2 he'.le,
      mul_lt_mul_of_pos_right (show E<3*(3:ℤ)^t by omega)
        (by positivity : 0<(3:ℤ)^n), (show -p≤E by omega)]
  by_contra! h
  exact h4.not_ge (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (by omega : t+n+1≤t*3))

theorem joint_gap {x y n t : ℕ} {D a b E p : ℤ} (f : Data n (x^2) D a b)
    (hn : 3≤n) (ht : 0<t) (hw : (3^n)^2≤3*x^2)
    (hs : 2*y^2+1=2*x^2+(3^n)^2) (hc : Legal n (x^2))
    (hy : D*y=b*3^n+a) (he : Near y t E p) :
    (3:ℤ)^(min n (3*t)) < 3^t*D := by
  let k := min n (3*t)
  have h0 := joint_ne f hn ht hw hs hc hy he
  have h1 : (3:ℤ)^k∣D*y-a := by
    rw [hy,add_sub_cancel_right]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (min_le_left _ _)) _
  have h2 : (3:ℤ)^k∣E*y-p := by
    apply dvd_trans _ he.2.2
    rw [←pow_mul,mul_comm t 3]
    exact pow_dvd_pow _ (min_le_right _ _)
  obtain ⟨u,hu⟩ := h1
  obtain ⟨v,hv⟩ := h2
  have heq : E*a-D*p=3^k*(D*v-E*u) := by linear_combination D*hv-E*hu
  have hd : 2∣D*v-E*u :=
    dvd_sub (dvd_mul_of_dvd_left (even_den f) _) (dvd_mul_of_dvd_left he.1.even _)
  have hz : D*v-E*u≠0 := fun h => h0 (sub_eq_zero.mp (by rw [heq,h,mul_zero]))
  have h3 := Int.le_of_dvd (abs_pos.mpr hz) ((dvd_abs _ _).mpr hd)
  have h4 : 2*(3:ℤ)^k ≤ |E*a-D*p| := by
    rw [heq,abs_mul,abs_of_pos (by positivity : 0<(3:ℤ)^k),mul_comm]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have ht3 := three_le ht
  have hs' := f.small
  have hd' := f.pos
  have ha : |a|<D := by rw [abs_lt];constructor <;> nlinarith [f.norm]
  have hE : 0<E ∧ E≤3^t+1 := by rcases he.1 with h|h <;> omega
  have hp := he.2.1
  have hl := abs_sub (E*a) (D*p)
  rw [abs_mul,abs_mul,abs_of_pos hE.1,abs_of_pos hd'] at hl
  change (3:ℤ)^k<3^t*D
  linarith only [h4,hl,mul_lt_mul_of_pos_left ha hE.1,
    mul_le_mul_of_nonneg_right hE.2 hd'.le,
    mul_le_mul_of_nonneg_left (show |p|≤(3:ℤ)^t-1 by omega) hd'.le]

end HalfRepeat
