import Scale
import Macroscopic

namespace HalfRepeat

theorem word_period {w : List ℕ} {n x y k : ℕ} (hw : w.length=2*n)
    (hn : 3≤n) (ht : w.getLast?=some 1) (hd : ∀ d∈w,d≤1)
    (hx : Nat.ofDigits 3 w=x^2) (hy : Nat.ofDigits 3 (w.map (·+1))=y^2)
    (hk : 0<k)
    (hr : (((3:ℤ)^n)^2-1)^2∣((3:ℤ)^k-1)*((3:ℤ)^n*(y:ℤ)-(x:ℤ))^2 ∨
      (((3:ℤ)^n)^2-1)^2∣((3:ℤ)^k-1)*((3:ℤ)^n*(y:ℤ)+(x:ℤ))^2) : w.length≤k := by
  obtain ⟨⟨he,hs,hl⟩,h⟩ := from_word hw ht hd hx hy
  rw [mul_comm 2 n,pow_mul] at he hs hl
  have h0 : 0<y := by
    have hh : 1<(3^n)^2 := Nat.one_lt_pow (by decide) (Nat.one_lt_pow (by omega) (by decide))
    by_contra! hz
    rw [show y=0 by omega] at he
    omega
  rw [hw]
  exact both_signs (x:=(x:ℤ)) (y:=(y:ℤ)) (X:=x^2) hn (by simp : ((x^2:ℕ):ℤ)=(x:ℤ)^2)
    (by exact_mod_cast he) (by exact_mod_cast hs) (by exact_mod_cast h0) hl h hk hr

theorem word_signed {w : List ℕ} {n x y i j l : ℕ} (hw : w.length=2*n)
    (hn : 3≤n) (ht : w.getLast?=some 1) (hd : ∀ d∈w,d≤1)
    (hx : Nat.ofDigits 3 w=x^2) (hy : Nat.ofDigits 3 (w.map (·+1))=y^2)
    (hr : Returns n x y) (hl : 0<l) (hi : i<j) (hj : j+l≤2*n)
    (eq : Aligned (Nat.ofDigits 3 w) i j l) :
    3^l < 4352^3 * (Nat.gcd x y)^12 := by
  obtain ⟨⟨he,hs,hlo⟩,h⟩ := from_word hw ht hd hx hy
  rw [mul_comm 2 n,pow_mul] at he hs hlo
  rw [hx] at eq
  exact gcd_bound hn he hs hlo hr h hl hi hj eq

theorem no_long_signed (K : ℕ) (hK : 0<K) :
    ∃ L₀ : ℕ, ∀ n x y i j l : ℕ, L₀<2*n → SFAWindow (2*n) x y →
      Returns n x y → Legal n (x^2) → i<j → j+l≤2*n → 2*n≤l*K →
      ¬Aligned (x^2) i j l := by
  obtain ⟨C,hC⟩ := ((A402459ABC.a402459_exp_gcd_finite (6*K) ((4352^3)^K)
    (by omega)).image Prod.fst).bddAbove
  refine ⟨max C 5,?_⟩
  intro n x y i j l hl hw hr hd hij hjl hk he
  have hin : 3≤n := by omega
  apply (show C<2*n by omega).not_ge
  refine hC ⟨(2*n,x,y),⟨hw,?_⟩,rfl⟩
  obtain ⟨h1,h2,h3⟩ := hw
  rw [mul_comm 2 n,pow_mul] at h1 h2 h3
  have hh : 0<l := by
    by_contra! h0
    rw [show l=0 by omega,zero_mul] at hk
    omega
  have hb := gcd_bound hin h1 h2 h3 hr hd hh hij hjl he
  have ht := Nat.pow_le_pow_left hb.le K
  rw [mul_pow,←pow_mul 3 l K,←pow_mul _ 12 K] at ht
  rw [show 2*(6*K)=12*K by omega]
  exact (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hk).trans ht

end HalfRepeat
