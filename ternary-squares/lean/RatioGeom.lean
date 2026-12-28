import FactorSpacing
import MixedBounds

namespace HalfRuns
namespace Factor

theorem bounds_six {m L x y z w : ℕ} (hl : L=2*(m+6) ∨ L=2*(m+6)+1)
    (hx : SFAWindow L x y) (hz : SFAWindow L z w) :
    (y-w<81*3^m ∧ x<540*3^m) ∨
    (y-w<135*3^m ∧ x<1080*3^m ∧ (y-w)%2=0) := by
  have hh : L=2*(m+2+4) ∨ L=2*(m+2+4)+1 := by omega
  have h1 := y_bounds (by omega : 0<m+2) hh hx
  have h2 := y_bounds (by omega : 0<m+2) hh hz
  rw [pow_add 3 m 2] at h1 h2
  have hp : 0<3^m := by positivity
  have ht := hx.2.1
  have hpow : (3:ℕ)^(2*(m+6))=531441*(3^m)^2 := by
    rw [mul_comm 2 (m+6),pow_mul,pow_add]
    ring
  rcases hl with h|h
  · left
    refine ⟨by omega,?_⟩
    rw [h,hpow] at ht
    by_contra! hn
    have := Nat.pow_le_pow_left hn 2
    nlinarith only [ht,this,Nat.zero_le ((3^m)^2)]
  · right
    refine ⟨by omega,?_,by omega⟩
    rw [h,pow_succ 3 (2*(m+6)),hpow] at ht
    by_contra! hn
    have := Nat.pow_le_pow_left hn 2
    nlinarith only [ht,this,Nat.zero_le ((3^m)^2)]

theorem normalized_size {m s L x y z w e : ℕ} (hl : L=2*(m+6) ∨ L=2*(m+6)+1)
    (hx : SFAWindow L x y) (hz : SFAWindow L z w)
    (hms : m≤s) (he : y-w=3^s*e) :
    (e<81 ∧ x<540*3^s) ∨ (e<135 ∧ x<1080*3^s ∧ e%2=0) := by
  have h1 := Nat.pow_le_pow_right (by decide : 0<3) hms
  have hp : 0<3^s := by positivity
  rcases bounds_six hl hx hz with ⟨h2,h3⟩|⟨h2,h3,h4⟩
  · left
    refine ⟨?_,by omega⟩
    apply lt_of_mul_lt_mul_left _ hp.le
    omega
  · right
    refine ⟨?_,by omega,?_⟩
    · apply lt_of_mul_lt_mul_left _ hp.le
      omega
    · have h5 : (3^s)%2=1 := by rw [Nat.pow_mod]; norm_num
      rwa [he,Nat.mul_mod,h5,one_mul,Nat.mod_mod] at h4

theorem rule_exception {U M x d e : ℕ}
    (hr : 2*x<5*U)
    (hs : (e<81 ∧ x<540*M) ∨ (e<135 ∧ x<1080*M ∧ e%2=0))
    (hp : 0<M)
    (h2 : 2*(U+M*d)*e+d^2*M=2*d*x)
    (ht : d=26 ∧ e=57 ∨ d=52 ∧ e=114) : False := by
  rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at hs h2 <;> omega

theorem largest_step {U V m : ℕ} (h : U<V) (he : U%3^m=V%3^m) :
    ∃ s : ℕ, m≤s ∧ U%3^s=V%3^s ∧ ¬ 3^(s+1) ∣ V-U := by
  have hd : 3^m ∣ V-U := (Nat.modEq_iff_dvd' h.le).mp (show U ≡ V [MOD 3^m] from he)
  obtain ⟨s,d,hs,hd'⟩ := Mixed.valuation_three (V-U) (by omega)
  have ha : ¬ 3^(s+1) ∣ V-U := by
    rw [hs,pow_succ,mul_dvd_mul_iff_left (by positivity : (3:ℕ)^s≠0)]
    exact hd'
  refine ⟨s,?_,(Nat.modEq_iff_dvd' h.le).mpr ⟨d,hs⟩,ha⟩
  by_contra! hn
  exact ha ((pow_dvd_pow 3 hn).trans hd)

end Factor
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Factor.bounds_six
#print axioms HalfRuns.Factor.normalized_size
#print axioms HalfRuns.Factor.rule_exception
#print axioms HalfRuns.Factor.largest_step
