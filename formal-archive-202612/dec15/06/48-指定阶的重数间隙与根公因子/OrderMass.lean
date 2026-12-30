import Mathlib

/-! Arithmetic checks for the exact filtered denominator and the last lift. -/
namespace A402459.OrderMass

theorem bias (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    1/2 ≤ u + (1-2*u^2)/2 := by nlinarith

theorem fixed_powers (e E s : ℕ) (he : 1 ≤ e) (hE : E ≤ e+1) :
    s*E ≤ (2*s)*e := by
  calc
    _ ≤ s*(2*e) := Nat.mul_le_mul_left s (by omega)
    _ = _ := by ring

theorem bounded_multiple (p i h a m : ℕ) (hp : p.Prime)
    (hh : 0<h) (hh' : h<p) (hf : p^i ∣ m) (ha : ¬p^i ∣ a) :
    ¬m ∣ h*a := by
  have hc : Nat.Coprime p h := hp.coprime_iff_not_dvd.mpr
    (fun hd => (Nat.le_of_dvd hh hd).not_gt hh')
  exact fun he => ha ((hc.pow_left i).dvd_of_dvd_mul_left (dvd_trans hf he))

theorem large_order (P m t : ℕ) (h : P ∣ m) (h₁ : m ∣ t) (ht : 0<t)
    (hs : t<P) : False := (Nat.le_of_dvd ht (dvd_trans h h₁)).not_gt hs

theorem filtered (D d x : ℕ) (hd : d ∣ D) (hx : Nat.Coprime d x) :
    d ∣ D / Nat.gcd D x := by
  have hc : Nat.Coprime d (Nat.gcd D x) := hx.coprime_dvd_right (Nat.gcd_dvd_right D x)
  apply hc.dvd_of_dvd_mul_right
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left D x)]
  exact hd

theorem gcd_part (e t : ℕ) (ht : t ≤ e) :
    t-min t (e-t)=2*t-e := by omega

theorem one_lift (e t : ℕ) (he : 1 ≤ e) :
    2*t-(e-1)=(2*t-e)+(if e≤2*t then 1 else 0) := by split <;> omega

theorem last_lift (e t : ℕ) (ht : 0<t) (hu : 2*t-e=0) (he : e≤2*t) :
    2*t=e ∧ 2≤e ∧ 2*t≤2*(e-1) := by omega

theorem arithmetic_orbit (a B : ℤ) (n : ℕ) :
    ∃ c : ℤ, a*(1+B)^n=a+n*a*B+c*B^2 := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨n*a+c*(1+B),?_⟩
    rw [pow_succ,←mul_assoc,hc,Nat.cast_succ]
    ring

theorem close_pair (s : Finset ℕ) (D H : ℕ)
    (hs : D<s.card) (hh : ∀ i∈s, i<H) :
    ∃ i ∈ s, ∃ j ∈ s, D ≤ j-i ∧ j-i < H := by
  have h₀ : s.Nonempty := Finset.card_pos.mp (by omega)
  let i := s.min' h₀
  let j := s.max' h₀
  have hi : i ∈ s := s.min'_mem _
  have hj : j ∈ s := s.max'_mem _
  have sub : s ⊆ Finset.Icc i j := by
    intro x hx
    exact Finset.mem_Icc.mpr ⟨s.min'_le x hx,s.le_max' x hx⟩
  have h₁ := Finset.card_le_card sub
  rw [Nat.card_Icc] at h₁
  have h₂ := hh j hj
  exact ⟨i,hi,j,hj,by omega,by omega⟩

theorem split_classes (a b n D : ℕ)
    (h : n ≤ (a / b + 1)*D) (hl : 4*D≤b) :
    4*n ≤ a+4*D := by
  have he : a/b*(4*D) ≤ a := (Nat.mul_le_mul_left (a/b) hl).trans (Nat.div_mul_le_self a b)
  nlinarith

theorem small_residue (N t u R M : ℤ) (h : N ∣ t-M*u)
    (hs : |t| + M*|u| < N) (hm : R<M) (hr : 0≤R) (ht : |t|≤R)
    (hu : u≠0) : False := by
  have hp : 0<M := by omega
  have hu' : 1 ≤ |u| := by have := abs_pos.mpr hu; omega
  have hlo := mul_le_mul_of_nonneg_left hu' hp.le
  have e : |M*u|=M*|u| := by rw [abs_mul,abs_of_pos hp]
  have hi := abs_sub_le t 0 (M*u)
  simp only [sub_zero,zero_sub,abs_neg] at hi
  have hh : |t-M*u| < N := by linarith
  have hn : t-M*u ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he,e] at ht
    linarith
  have hd : N ∣ |t-M*u| := by
    rcases le_total 0 (t-M*u) with h₀|h₀
    · rw [abs_of_nonneg h₀]; exact h
    · rw [abs_of_nonpos h₀]; exact dvd_neg.mpr h
  exact hh.not_ge (Int.le_of_dvd (abs_pos.mpr hn) hd)

theorem common_lift (e t : ℕ) (ht : 0<t) (h : 2*t ≤ e-1) :
    2 ≤ e-1 := by omega

#print axioms bias
#print axioms fixed_powers
#print axioms bounded_multiple
#print axioms large_order
#print axioms filtered
#print axioms gcd_part
#print axioms one_lift
#print axioms last_lift
#print axioms arithmetic_orbit
#print axioms close_pair
#print axioms split_classes
#print axioms small_residue
#print axioms common_lift
end A402459.OrderMass
