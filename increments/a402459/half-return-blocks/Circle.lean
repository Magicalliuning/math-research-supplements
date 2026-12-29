import Macroscopic

namespace HalfRepeat

/-- Read from two concatenated copies. Starts will be restricted to one
period, and the width will not exceed the length of the word. -/
def circle (L X i l : ℕ) := chunk (X+3^L*X) i l

theorem early {L X i r : ℕ} (h : i+r≤L) :
    circle L X i r=chunk X i r := by
  unfold circle chunk
  rw [← Nat.mod_mul_right_div_self,←pow_add]
  obtain ⟨a,ha⟩ := pow_dvd_pow 3 h
  rw [ha,mul_assoc,Nat.add_mul_mod_self_left,pow_add,Nat.mod_mul_right_div_self]

theorem wrap {L X i r : ℕ} (h : X<3^L) (hi : L ≤ i) :
    circle L X i r=chunk X (i-L) r := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hi
  unfold circle chunk
  rw [pow_add,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by positivity : 0<3^L),
    Nat.div_eq_of_lt h,zero_add,Nat.add_sub_cancel_left]

theorem extract {L X i j l : ℕ} (h : X<3^L) (hi : i<j) (hj : j<L)
    (hl : 0<l) (hw : l≤L) (he : circle L X i l=circle L X j l) :
    ∃ a b, a<b ∧ b+(l+2)/3≤L ∧ chunk X a ((l+2)/3)=chunk X b ((l+2)/3) := by
  let r := (l+2)/3
  have hs (s : ℕ) (h1 : s+r≤l) : circle L X (i+s) r=circle L X (j+s) r :=
    subchunk he h1
  by_cases h1 : j+r≤L
  · have hh := hs 0 (by omega)
    rw [add_zero,add_zero,early (by omega),early h1] at hh
    exact ⟨i,j,hi,h1,hh⟩
  let p := L-j
  by_cases h2 : i+p+r≤L
  · have hh := hs p (by omega)
    rw [early h2,wrap h (by omega : L ≤ j+p)] at hh
    exact ⟨j+p-L,i+p,by omega,by omega,hh.symm⟩
  let q := L-i
  have hh := hs q (by omega)
  rw [wrap h (by omega : L ≤ i+q),wrap h (by omega : L ≤ j+q)] at hh
  exact ⟨i+q-L,j+q-L,by omega,by omega,hh⟩

theorem circle_bound {n x y l i j : ℕ} (hn : 0<n)
    (he : 2*y^2+1=2*x^2+(3^n)^2) (hx : 2*x^2<(3^n)^2)
    (hr : Returns n x y) (hd : Legal n (x^2))
    (hl : 0<l) (hw : l≤2*n) (hi : i<j) (hj : j<2*n)
    (eq : circle (2*n) (x^2) i l=circle (2*n) (x^2) j l) :
    3^l < 2048^9 * (Nat.gcd x y)^36 := by
  have hlt : x^2<3^(2*n) := by rw [mul_comm 2 n,pow_mul];omega
  obtain ⟨a,b,ha,hb,hc⟩ := extract hlt hi hj hl hw eq
  have hp := finite_scale hn he hx hr hd (by omega : 0<(l+2)/3) ha hb hc
  have hq := Nat.pow_lt_pow_left hp (by decide : 3≠0)
  rw [mul_pow,←pow_mul 3,←pow_mul 2048,←pow_mul (Nat.gcd x y)] at hq
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : l≤(l+2)/3*3)) hq

theorem no_long_cyclic_repeat (K : ℕ) (hK : 0<K) :
    ∃ L₀ : ℕ, ∀ n x y i j l : ℕ, L₀<2*n → SFAWindow (2*n) x y →
      Returns n x y → Legal n (x^2) → i<j → j<2*n → l≤2*n → 2*n≤l*K →
      circle (2*n) (x^2) i l ≠ circle (2*n) (x^2) j l := by
  obtain ⟨C,hC⟩ := no_long_repeat (3*K) (by omega)
  refine ⟨C,?_⟩
  intro n x y i j l hl hw hr hd hi hj hlen hk heq
  have hlt : x^2<3^(2*n) := by have := hw.2.1;omega
  have hpos : 0<l := by by_contra! h;rw [show l=0 by omega,zero_mul] at hk;omega
  obtain ⟨a,b,ha,hb,hc⟩ := extract hlt hi hj hpos hlen heq
  apply hC n x y a b ((l+2)/3) hl hw hr hd ha hb _ hc
  rw [←mul_assoc]
  exact hk.trans (Nat.mul_le_mul_right _ (by omega))

end HalfRepeat
