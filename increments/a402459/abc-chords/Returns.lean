import ScaleTrade

namespace ChordABC

/-- Matching residues of a common signed-root return determine a whole
window once the precision is above the determinant threshold. -/
theorem same_return (m : ℕ) (hm : 1≤m) :
    ∃ C : ℕ, ∀ L t v : ℕ, ∀ x y z w D p : ℤ, C<L →
      (m+2)*L+3*v*(m+1)≤9*t*(m+1) → Window L x y → Window L z w →
      ¬(3:ℤ)^(v+1)∣x → ¬(3:ℤ)∣D →
      ((3:ℤ)^t)^3∣D*y-p → ((3:ℤ)^t)^3∣D*w-p → x^2=z^2 ∧ y=w := by
  obtain ⟨C,hC⟩ := square_suffix m hm
  refine ⟨C,?_⟩
  intro L t v x y z w D p hl hk hx hz hv hd hy hw
  have h1 : 3*v*(m+1)≤9*t*(m+1) := by omega
  have ht : v≤3*t := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<m+1 by omega)
    linarith only [h1]
  obtain ⟨k,hk'⟩ := Nat.exists_eq_add_of_le ht
  have he : v*(m+1)+k*(m+1)=3*t*(m+1) := by rw [←add_mul,←hk']
  apply hC L k v x y z w hl (by linarith only [he,hk]) hx hz hv
  have hh := dvd_sub hy hw
  rw [sub_sub_sub_cancel_right,←mul_sub,←pow_mul,mul_comm t 3,hk'] at hh
  have hh' : (3:ℤ)^(v+k)∣y-w :=
    cancel_dvd (v:=0) (k:=v+k) (by simpa using hh) (by simpa using hd : ¬(3:ℤ)^1∣D)
  rw [show x^2-z^2=(y-w)*(y+w) by linarith only [hx.eq,hz.eq]]
  exact dvd_mul_of_dvd_left hh' _

/-- Why bounding the four-term radical merely by 6xy has no exponent saving
at exponent two, even though the last coordinate of the tuple is -1. -/
theorem raw_height {L x y : ℕ} (hl : 0<L) (he : 2*y^2+1=2*x^2+3^L)
    (hs : 3^L≤3*x^2) : max (2*y^2) (3^L) ≤ 6*x*y := by
  have hp : 3≤3^L := by simpa using Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hl
  have hx : x≤y := by nlinarith
  have hh := Nat.mul_le_mul_left x hx
  exact max_le (by linarith) (by linarith)

end ChordABC
