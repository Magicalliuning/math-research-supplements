import ThabitSmoothDivisorSums
import ThabitOddCoefficientDivisor

/-! Trial divisors for smooth divisor sums of the three special entries. -/
namespace ThabitSmoothDescent
open ArithmeticFunction
open ThabitSmoothDivisorSums (Smooth)

private theorem difference {x : ℕ} (hx : 1≤x) : x^2-1 = (x+1)*(x-1) := by
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hx
  simp only [Nat.add_sub_cancel_left]
  rw [show (1+y)^2=1+(1+y+1)*y by ring]; omega

private theorem square_mod {x M : ℕ} (hx : 0<x) (h : ∀ p, p.Prime → p∣x → M∣p+1) : x^2≡1 [MOD M] := by
  induction x using induction_on_primes with
  | zero => omega
  | one => simp [Nat.ModEq]
  | prime_mul p x pr ih =>
    have a := h p pr (dvd_mul_right ..)
    have pos : 1≤p^2 := Nat.one_le_pow _ _ pr.pos
    have z : p^2≡1 [MOD M] := by
      apply Nat.ModEq.symm
      apply (Nat.modEq_iff_dvd' pos).mpr
      rw [difference pr.pos]; exact dvd_mul_of_dvd_left a _
    have b := ih (Nat.pos_of_mul_pos_left hx) (fun q hq qd => h q hq (dvd_mul_of_dvd_right qd p))
    simpa only [mul_pow,mul_one] using z.mul b

private theorem small_three_part {a e : ℕ} (coef : a=3 ∨ a=9) :
    ∃ p, p.Prime ∧ p∣a*2^e-1 ∧ ¬3*a∣p+1 := by
  let x := a*2^e-1
  have ep := Nat.two_pow_pos e
  have one : x+1 = a*2^e := Nat.sub_add_cancel (Nat.mul_pos (by omega) ep)
  have hx : 1<x := by have := Nat.mul_le_mul_left a ep; omega
  have d3 : 3∣x+1 := one ▸ dvd_mul_of_dvd_left (by rcases coef with rfl|rfl <;> decide) _
  by_contra! all
  have sq := square_mod (x:=x) (M:=3*a) (by omega) all
  have dv := sq.symm.dvd'
  rw [difference hx.le,one,Nat.mul_assoc,Nat.mul_comm 3 a] at dv
  have poss := Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left (show 0<a by omega) dv)
  rcases poss with pow|minus
  · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow pow)
  · omega

private theorem form_of_smooth {p : ℕ} (s : Smooth (p+1)) : ∃ t j : ℕ, p+1=3^j*2^t := by
  obtain ⟨t,u,nd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.succ_ne_zero p) 2 (by decide)
  obtain ⟨a,b,dv⟩ := s
  change p+1=2^t*u at eq
  have d := (show u∣p+1 from by rw [eq]; exact dvd_mul_left ..).trans dv
  have odd := Nat.odd_iff.mpr (show u%2=1 by omega)
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp ((odd.coprime_two_right.pow_right a).dvd_of_dvd_mul_left d)
  exact ⟨t,j,eq.trans (Nat.mul_comm ..)⟩

/-- Apart from 7, smoothness of the divisor sum of a composite entry forces a
proper prime divisor in the same two coefficient families at a bounded index. -/
theorem earlier {a e : ℕ} (form : a=3 ∨ a=9 ∧ Odd e) (he : 0<e)
    (comp : ¬(a*2^e-1).Prime) (smooth : Smooth (sigma 1 (a*2^e-1))) :
    7∣a*2^e-1 ∨ ∃ p u t : ℕ, p.Prime ∧ p∣a*2^e-1 ∧ p<a*2^e-1 ∧
      (u=3 ∨ u=9 ∧ a=9) ∧ p+1=u*2^t ∧ t^2≤(if u=3 then 4*e+16*t else 8*e+20*t) := by
  have coef : a=3 ∨ a=9 := form.imp_right And.left
  obtain ⟨p,pr,dv,nd⟩ := small_three_part (e:=e) coef
  have ep := Nat.two_pow_pos e
  have pos : 0<a*2^e-1 := by have := Nat.mul_le_mul_left a ep; omega
  have ev : 2∣a*2^e := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (show 1≤e by omega)) a
  have odd : Odd (a*2^e-1) := Nat.odd_iff.mpr (by omega)
  obtain ⟨t,j,eq⟩ := form_of_smooth ((ThabitSmoothDivisorSums.factors odd smooth).2 p pr dv)
  have proper := lt_of_le_of_ne (Nat.le_of_dvd pos dv) (fun h => comp (h ▸ pr))
  by_cases zero : j=0
  · have only := (ThabitSevenCost.entry coef he p pr dv).2 t (by simpa [zero] using eq)
    exact Or.inl (only ▸ dv)
  right
  have no3 : j<3 := by
    by_contra! le
    have d := (Nat.pow_dvd_pow 3 le).trans (dvd_mul_right (3^j) (2^t))
    rw [←eq] at d; exact nd ((show 3*a∣3^3 by rcases coef with rfl|rfl <;> decide).trans d)
  by_cases low : j=1
  · have sh : p+1=3*2^t := by simpa [low] using eq
    exact ⟨p,3,t,pr,dv,proper,Or.inl rfl,sh,by simpa using ThabitOddCoefficientDivisor.quadratic (L:=2) form (by decide) sh proper dv (by decide)⟩
  have hi : j=2 := by omega
  have sh : p+1=9*2^t := by simpa [hi] using eq
  have a9 : a=9 := coef.resolve_left (fun a3 => nd (by rw [a3,sh]; exact dvd_mul_right ..))
  exact ⟨p,9,t,pr,dv,proper,Or.inr ⟨rfl,a9⟩,sh,by simpa using ThabitOddCoefficientDivisor.quadratic (L:=4) form (by decide) sh proper dv (by decide)⟩

#print axioms earlier
end ThabitSmoothDescent
