import Circle

namespace HalfRepeat

/-- The carry when subtracting the shifted root from a power of three. -/
def carry (n y : ℕ) := (3^n-y)^2/3^n

theorem floor_bound {n x y : ℕ} (hn : 0<n) (hw : SFAWindow (2*n) x y)
    (hr : Returns n x y) :
    3^n < 1024 * (Nat.gcd x y)^4 * (carry n y+1) := by
  obtain ⟨he,hs,_⟩ := hw
  rw [mul_comm 2 n,pow_mul] at he hs
  obtain ⟨hg,h3,p,q,j,hpq,hj⟩ := gcd_chart hn he hr
  obtain ⟨D,a,b,h,hD,hy⟩ := one_coord hn hpq he hs hg h3 hj
  let T := (3:ℕ)^n
  let g := Nat.gcd x y
  have ht : 0<T := by unfold T;positivity
  have hys : y<T := by
    by_contra! ha
    have hh := Nat.pow_le_pow_left ha 2
    unfold T at hh
    omega
  let u := T-y
  have hu : 0<u := by omega
  have hi : (3:ℤ)^n=(y:ℤ)+u := by
    have : (3:ℤ)^n = T := by unfold T;push_cast;rfl
    omega
  have h2 : a<D := by
    have := h.small
    have := h.norm
    nlinarith
  have ht' : T < 32*g^2*u := by
    have h1 := mul_le_mul_of_nonneg_right (show b+1≤D by have := h.small;omega)
      (show 0 ≤ (3:ℤ)^n by positivity)
    have hh : (3:ℤ)^n < D*((u:ℤ)+1) := by
      linarith only [h1,h2,hy,congrArg (fun t => D*t) hi]
    have h3 : (3:ℤ)^n < 32*(g:ℤ)^2*u := by
      change D≤16*(g:ℤ)^2 at hD
      have h4 := mul_le_mul_of_nonneg_left (show (u:ℤ)+1≤2*u by omega) h.pos.le
      linarith only [hh,h4,mul_le_mul_of_nonneg_right hD (Int.natCast_nonneg u)]
    unfold T
    exact_mod_cast h3
  have hsq : u^2<T*(carry n y+1) := Nat.lt_mul_div_succ _ ht
  apply Nat.lt_of_mul_lt_mul_left _ (a:=T)
  change T*T<T*(1024*g^4*(carry n y+1))
  linarith only [Nat.pow_lt_pow_left ht' (by decide : 2≠0),Nat.mul_le_mul_left (1024*g^4) hsq.le]

/-- In particular, the whole zero-carry and subexponential-carry range
is finite in this half-return class. No digit hypothesis is used. -/
theorem carry_finite (K : ℕ) (hK : 0<K) :
    {p : ℕ × ℕ × ℕ | SFAWindow p.1 p.2.1 p.2.2 ∧
      ∃ n : ℕ, p.1=2*n ∧ 0<n ∧ Returns n p.2.1 p.2.2 ∧
        (carry n p.2.2+1)^K * 3^n ≤ (3^n)^K}.Finite := by
  apply (A402459ABC.a402459_exp_gcd_finite (4*K) ((1024^K)^2) (by omega)).subset
  rintro ⟨L,x,y⟩ ⟨hw,n,hl,hn,hr,hc⟩
  change L=2*n at hl
  subst L
  refine ⟨hw,?_⟩
  let g := Nat.gcd x y
  let T := 3^n
  have ht : 0<T := by unfold T; positivity
  have h1 : T ≤ 1024^K*(g^4)^K := by
    have h2 := Nat.pow_le_pow_left (floor_bound hn hw hr).le K
    rw [mul_pow,mul_pow] at h2
    apply Nat.le_of_mul_le_mul_right _ (show 0<T^K by positivity)
    change (carry n y+1)^K*T ≤ T^K at hc
    change T^K ≤ 1024^K*(g^4)^K*(carry n y+1)^K at h2
    linarith only [Nat.mul_le_mul_left T h2,Nat.mul_le_mul_left (1024^K*(g^4)^K) hc]
  have h3 := Nat.pow_le_pow_left h1 2
  rw [mul_pow,←pow_mul g 4 K,←pow_mul g] at h3
  rw [mul_comm 2 n,pow_mul, mul_comm 2 (4*K)]
  exact h3

end HalfRepeat
