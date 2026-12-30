import Defect

namespace TernaryGap

/-- V is B in the minus case and the digitwise complement of B otherwise. -/
def Formula (T A V c D p : ℤ) : Prop :=
  (D=T-1 ∧ 2*p^2=2*A-2*T*(2*A-V)+2*T^2*c-(T-1)^2) ∨
  (D=T+1 ∧ 2*p^2=2*A+2*T*(2*A-V)+2*T^2*(c-1)-3*T-1)

theorem carry_range {T A V c D p : ℤ}
    (ht : 3≤T) (ha : 0≤A ∧ 2*A<T) (hv : 0≤V ∧ 2*V<T)
    (hp : |p|<T) (hf : Formula T A V c D p) : 0≤c ∧ c≤2 := by
  have h1 : p^2≤(T-1)^2 := sq_le_sq.mpr (by rw [abs_of_nonneg (show 0≤T-1 by omega)];omega)
  have h2 : 2*A≤T-1 := by omega
  have h3 : 2*V≤T-1 := by omega
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0≤T by omega)
  have h5 := mul_le_mul_of_nonneg_left h3 (show 0≤T by omega)
  have h6 := mul_nonneg (show 0≤T by omega) ha.1
  have h7 := mul_nonneg (show 0≤T by omega) hv.1
  constructor
  · by_contra! hh
    have h8 := mul_le_mul_of_nonneg_left (show c≤ -1 by omega) (sq_nonneg T)
    rcases hf with ⟨_,hf⟩|⟨_,hf⟩ <;>
      linarith only [hf,h4,h5,h6,h7,h8,h2,ht,sq_nonneg p,sq_nonneg T]
  · by_contra! hh
    have h8 := mul_le_mul_of_nonneg_left (show 3≤c by omega) (sq_nonneg T)
    rcases hf with ⟨_,hf⟩|⟨_,hf⟩ <;>
      linarith only [hf,h4,h5,h6,h7,h8,ha.1,h1,ht,sq_nonneg T]

theorem possibilities {T A V C c z : ℤ} (ht : 3≤T) (ho : T%2=1)
    (ha : 0≤A ∧ 2*A<T) (hv : 0≤V ∧ 2*V<T) (hc : 0≤C ∧ 2*C<T)
    (hh : 0≤c ∧ c≤2) (he : c=A+C-2*V+T*z) :
    (c=0 ∧ A+C=2*V) ∨ (c=1 ∧ A+C=2*V+1) ∨
    (c=1 ∧ A=0 ∧ C=0 ∧ 2*V=T-1) ∨
    (c=2 ∧ A+C=2*V+2) ∨ (c=2 ∧ A+C=1 ∧ 2*V=T-1) := by
  have hz : z=0 ∨ z=1 := by
    by_contra! h
    rcases (show z≤ -1 ∨ 2≤z by omega) with h|h <;>
      have := mul_le_mul_of_nonneg_left h (show 0≤T by omega) <;> omega
  rcases hz with rfl|rfl <;> simp only [mul_zero,mul_one] at he <;> omega

theorem carry_zero {T A V D p : ℤ} (ht : 3≤T) (ha : 0≤A ∧ 2*A<T)
    (he : A=V) (hf : Formula T A V 0 D p) : False := by
  subst V
  have h1 := mul_le_mul_of_nonneg_left (show 2*A≤T-1 by omega) (show 0≤T by omega)
  have h2 := mul_nonneg (show 0≤T-1 by omega) ha.1
  rcases hf with ⟨_,hf⟩|⟨_,hf⟩ <;>
    linarith only [h1,h2,hf,ha.2,ht,sq_nonneg p,sq_nonneg T,sq_nonneg (T-2)]

theorem carry_wrap {T V D p : ℤ} (ht : 3≤T) (hp : |p|<T)
    (hv : 2*V=T-1) (hf : Formula T 0 V 1 D p) : False := by
  have hu : p^2≤(T-1)^2 := sq_le_sq.mpr (by rw [abs_of_nonneg (show 0≤T-1 by omega)];omega)
  rcases hf with ⟨_,hf⟩|⟨_,hf⟩ <;>
    linarith only [hf,congrArg (fun z => T*z) hv,hu,ht,sq_nonneg p,sq_nonneg T]

theorem carry_last {T A V D p : ℤ} (ht : 3≤T) (hp : |p|<T)
    (ha : 0≤A) (hv : 4*A≤T+2*V+1) (he : 0<A → V≤2*A)
    (hf : Formula T A V 2 D p) : D=T+1 ∧ A=0 := by
  have hu : p^2≤(T-1)^2 := sq_le_sq.mpr (by rw [abs_of_nonneg (show 0≤T-1 by omega)];omega)
  rcases hf with ⟨_,hf⟩|⟨hd,hf⟩
  · linarith only [hf,hu,ht,ha,mul_le_mul_of_nonneg_left hv (show 0≤T by omega)]
  refine ⟨hd,?_⟩
  by_contra! h
  have hh : 1≤A := by omega
  linarith only [hf,hu,ht,hh,mul_le_mul_of_nonneg_left (he hh) (show 0≤T by omega)]

end TernaryGap
