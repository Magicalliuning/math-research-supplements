import Mathlib

/-! Local checks for the order cut and the last lifted prime. -/
namespace A402459.OrderCut
open Polynomial

theorem avoid {F : Type*} [Field F] (x : F) (P : Polynomial F)
    (nz : P ≠ 0) (n : ℕ) (hd : P.natDegree < n) (ho : n < orderOf x) :
    ∃ l : ℕ, 1 ≤ l ∧ l ≤ n ∧ P.eval (x^l) ≠ 0 := by
  classical
  by_contra! h
  let s := Finset.Icc 1 n
  have inc : (s : Set ℕ) ⊆ Set.Iio (orderOf x) := by
    intro i hi
    exact lt_of_le_of_lt (Finset.mem_Icc.mp hi).2 ho
  have inj : Set.InjOn (fun i : ℕ => x^i) (s : Set ℕ) := pow_injOn_Iio_orderOf.mono inc
  have sub : s.image (fun i : ℕ => x^i) ⊆ P.roots.toFinset := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, mem_roots nz]
    exact h i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  have hc := (Finset.card_le_card sub).trans
    ((Multiset.toFinset_card_le P.roots).trans (card_roots' P))
  rw [Finset.card_image_of_injOn inj] at hc
  have hs : s.card = n := by simp [s]
  omega

theorem power_survives {F : Type*} [Field F] (x : F)
    (p i b : ℕ) (hp : p.Prime) (hx : 0 < orderOf x)
    (hm : p^i ∣ orderOf x) (hb : ¬ p^i ∣ b) (hb' : b ≠ 0) :
    p ≤ orderOf (x^b) := by
  rw [orderOf_pow' x hb']
  have h₁ := Nat.gcd_dvd_left (orderOf x) b
  have h₂ := Nat.gcd_dvd_right (orderOf x) b
  have h₃ := Nat.div_mul_cancel h₁
  have pos : 0 < orderOf x / Nat.gcd (orderOf x) b := by
    apply Nat.pos_of_ne_zero
    intro hn
    rw [hn, zero_mul] at h₃
    exact hx.ne h₃
  apply Nat.le_of_dvd pos
  by_contra nd
  have hc := (hp.coprime_iff_not_dvd.mpr nd).pow_left i
  apply hb
  apply dvd_trans _ h₂
  apply hc.dvd_of_dvd_mul_right
  rw [mul_comm,h₃]
  exact hm

theorem last_step (s j e f t : ℕ)
    (hf : 0 < f) (hj : 1 ≤ j) (he : e=f+s)
    (ha : f+j-1<t) (ht : t≤e) :
    1 ≤ e-t+1 ∧ e-t+1 ≤ s-j+1 ∧
    (j-1)+(t-f-j)=s-(e-t+1) ∧ f+(s-(e-t+1))=t-1 ∧ 1≤t-1 := by omega

theorem index_bound (a r k L : ℕ) (hr : 0<r) (hk : 1 ≤ k) (he : L=a*r^k) :
    a ≤ L/r := by
  apply (Nat.le_div_iff_mul_le hr).mpr
  rw [he]
  exact Nat.mul_le_mul_left a (by simpa using Nat.pow_le_pow_right hr hk)

theorem grid_inside (k b l u L r i j : ℕ) (hp : 0 < r)
    (h₁ : 32*(k+5*l*b+1) ≤ L) (h₂ : u ≤ L/r)
    (hi : i ≤ 5) (hj : j < r/32) : k+i*l*b+j*u < L/4 := by
  have e := (Nat.le_div_iff_mul_le hp).mp h₂
  have e' : 32*j*u ≤ L := by
    calc
      _ ≤ r*u := Nat.mul_le_mul_right _ (by omega)
      _ = u*r := Nat.mul_comm _ _
      _ ≤ L := e
  have e'' : i*l*b ≤ 5*l*b := Nat.mul_le_mul_right b (Nat.mul_le_mul_right l hi)
  rw [mul_assoc 32 j u] at e'
  omega

theorem no_other_prime (p r m : ℕ) (hr : p < r) (hp : 1 < p) (hm : m ∣ p-1) :
    ¬ r ∣ m := by
  intro h
  have := Nat.le_of_dvd (show 0 < p-1 by omega) (dvd_trans h hm)
  omega

theorem no_cross (p r m : ℕ) (hc : Nat.Coprime p r) (hn : ¬ p*r ∣ m) :
    ¬ p ∣ m ∨ ¬ r ∣ m := by
  by_contra! h
  exact hn (hc.mul_dvd_of_dvd_of_dvd h.1 h.2)

theorem cross_cut (D a b r : ℕ) (hd : D ∣ Nat.lcm a b) (hr : r.Prime)
    (hb : ¬ r ∣ b) (k : ℕ) (hk : r^k ∣ D) : r^k ∣ a := by
  have hm := dvd_trans hk (dvd_trans hd (Nat.lcm_dvd_mul a b))
  exact ((hr.coprime_iff_not_dvd.mpr hb).pow_left k).dvd_of_dvd_mul_right hm

theorem denominator_gap (D u v r : ℕ) (h : D ∣ r*u*v) : D^2 ∣ r^2*u^2*v^2 := by
  rw [← mul_pow,← mul_pow]
  exact pow_dvd_pow_of_dvd h _

theorem valuation_gap (s t : ℕ) (ht : t=s+1) (hs : 0<s) :
    2*t-2*s=2 ∧ 2*t-3*s=(if s=1 then 1 else 0) ∧ 2*t-4*s=0 := by
  split <;> omega

theorem check_prime_loss :
    11^3 ∣ (3^110-1:ℕ) ∧ ¬ (11^3 ∣ Nat.lcm (3^10-1) (3^22-1)) ∧
    11^2 ∣ (3^10-1:ℕ) := by decide

#print axioms avoid
#print axioms power_survives
#print axioms last_step
#print axioms index_bound
#print axioms grid_inside
#print axioms no_other_prime
#print axioms no_cross
#print axioms cross_cut
#print axioms denominator_gap
#print axioms valuation_gap
#print axioms check_prime_loss
end A402459.OrderCut
