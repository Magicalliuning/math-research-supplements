import ThabitDensityEscape
import ThabitSmoothDescent

/-! Infinitely often, smoothness of individual divisor sums tests primality of
both adjacent Thābit numbers without any restriction on their 3-adic valuations. -/
namespace ThabitSmoothOnEscapes
open ArithmeticFunction
open ThabitNumber (thabitNumber)
open ThabitSmoothDivisorSums (Smooth)
open ThabitSieveCount (DivisorHit)

private theorem linear {n e : ℕ} (hn : 64≤n) (member : e=n-1 ∨ e=n)
    (escape : ∀ t, ¬DivisorHit t n) :
    (thabitNumber e).Prime ↔ Smooth (sigma 1 (thabitNumber e)) := by
  have he : 0<e := by omega
  change (3*2^e-1).Prime ↔ Smooth (sigma 1 (3*2^e-1))
  constructor
  · intro pr
    rw [ThabitDyadicProducts.sigma_prime pr,Nat.sub_add_cancel (Nat.mul_pos (by decide) (Nat.two_pow_pos _))]
    exact ⟨e,1,by simp [Nat.mul_comm]⟩
  · intro sm; by_contra no
    rcases ThabitSmoothDescent.earlier (Or.inl rfl) he no sm with seven|⟨p,u,t,pr,dv,_,ucond,sh,bound⟩
    · have one := ((ThabitMersenneDivisors.iff_dvd (t:=3) (by decide) 1 e).mp seven).2
      exact (by decide : ¬3∣1) one
    have three : u=3 := by omega
    subst u; simp only [if_true] at bound
    have pos : 0<t := by
      by_contra! z; have : t=0 := by omega
      rw [this,pow_zero,mul_one] at sh
      have p2 : p=2 := by omega
      rw [p2] at dv
      have even := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (show 1≤e by omega)) 3
      have ep := Nat.two_pow_pos e; omega
    have small : t+1<n := by
      by_contra! le
      have t21 : 21≤t := by omega
      have m := Nat.mul_le_mul_right t t21
      have en : e≤n := by omega
      nlinarith only [le,bound,m,en,hn,t21]
    have id : p=thabitNumber t := by unfold thabitNumber; omega
    apply escape t
    refine ⟨pos,small,?_⟩
    rw [id] at dv
    rcases member with f|f
    · exact Or.inl (f ▸ dv)
    · exact Or.inr (Or.inl (f ▸ dv))

/-- The joint criterion holds at every sufficiently large escape index. -/
theorem pointwise {n : ℕ} (hn : 64≤n) (escape : ∀ t, ¬DivisorHit t n) :
    ((thabitNumber (n-1)).Prime ↔ Smooth (sigma 1 (thabitNumber (n-1)))) ∧
    ((thabitNumber n).Prime ↔ Smooth (sigma 1 (thabitNumber n))) :=
  ⟨linear hn (Or.inl rfl) escape,linear hn (Or.inr rfl) escape⟩

theorem unbounded (N : ℕ) : ∃ n>N,
    ((thabitNumber (n-1)).Prime ↔ Smooth (sigma 1 (thabitNumber (n-1)))) ∧
    ((thabitNumber n).Prime ↔ Smooth (sigma 1 (thabitNumber n))) := by
  obtain ⟨n,large,free⟩ := ThabitDensityEscape.unbounded_escape (N+64)
  exact ⟨n,by omega,pointwise (by omega) free⟩

#print axioms pointwise
#print axioms unbounded
end ThabitSmoothOnEscapes
