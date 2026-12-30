import OffsetLine

namespace HalfRuns
namespace Sharp

/-- R is the exact power of three in the low block. The two alternatives
are a full carry through those zeros or a strictly shorter carry. -/
theorem step_class {A B C t e : ℕ} (he : 1≤e) (ht : e<t)
    (ha : MirrorDigits t A) (hb : MirrorDigits t B) (hc : MirrorDigits t C)
    (ha' : A<3^t) (hb' : B<3^t) (h0 : 3^e ∣ A) (h1 : ¬3^(e+1) ∣ A)
    (hl : A+C=2*B+2) :
    (A≤B ∧ 6*B+3≤6*A+3^e) ∨ 2*B+3^e+1=2*A := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le ht.le
  subst t
  let R := 3^e
  let a := A/R
  let b := B/R
  let c := C/R
  let u := B%R
  let v := C%R
  have hR : 1<R := Nat.one_lt_pow (by omega) (by decide)
  have ho : R%2=1 := by unfold R;rw [Nat.pow_mod];norm_num
  have hA : R*a=A := Nat.mul_div_cancel' h0
  have hB : u+R*b=B := Nat.mod_add_div B R
  have hC : v+R*c=C := Nat.mod_add_div C R
  have h3 : ¬3 ∣ a := by
    intro h
    apply h1
    rw [pow_succ,← hA]
    exact mul_dvd_mul (dvd_refl R) h
  have hu : 2*u<R := hb e (by omega)
  have hv : 2*v<R := hc e (by omega)
  have hu' : 3*u<R → 6*u+3≤R := by
    intro h
    have hr : R=3^(e-1)*3 := by rw [← pow_succ,Nat.sub_add_cancel he]
    have hq := hb (e-1) (by omega)
    have hu0 : B%3^(e-1)=u := by
      rw [← Nat.mod_mod_of_dvd B (pow_dvd_pow 3 (by omega : e-1≤e))]
      exact Nat.mod_eq_of_lt (by change u<3^(e-1);omega)
    rw [hu0] at hq
    omega
  have hhe : R*a+(v+R*c)=2*(u+R*b)+2 := by rw [hA,hC,hB,hl]
  rw [pow_add] at ha' hb'
  have ha0 : a<3^k := (Nat.div_lt_iff_lt_mul (by omega : 0<R)).mpr (by rw [mul_comm];exact ha')
  have hb0 : b<3^k := (Nat.div_lt_iff_lt_mul (by omega : 0<R)).mpr (by rw [mul_comm];exact hb')
  have ha1 : MirrorDigits k a := Coupled.suffix (s:=e) ha
  have hb1 : MirrorDigits k b := Coupled.suffix (s:=e) hb
  have hc1 : MirrorDigits k c := Coupled.suffix (s:=e) hc
  rcases two_offset (by omega) hR ho ha1 hb1 hc1 ha0 hb0 h3 hu hv hu' hhe with h|h
  · rw [h.1] at hA
    change (A≤B ∧ 6*B+3≤6*A+R) ∨ 2*B+R+1=2*A
    left
    omega
  · rw [h.1,mul_add,mul_one] at hA
    change (A≤B ∧ 6*B+3≤6*A+R) ∨ 2*B+R+1=2*A
    right
    omega

theorem value_bounds {A R T : ℕ} (h0 : R ∣ A) (h1 : ¬3*R ∣ A)
    (h2 : R ∣ T) (ha : 2*A<T) : R≤A ∧ 2*A+R≤T := by
  have hp : 0<A := Nat.pos_of_ne_zero (by intro h;rw [h] at h1;exact h1 (dvd_zero _))
  have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt ha)
    (Nat.dvd_sub h2 (dvd_mul_of_dvd_right h0 2))
  exact ⟨Nat.le_of_dvd hp h0,by omega⟩

end Sharp
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Sharp.step_class
#print axioms HalfRuns.Sharp.value_bounds
