import EveryCarry

/-!
# Long zero runs after dyadic scaling
Liuning Peng (@Magicalliuning), with OpenAI Codex.
This extends the carry-parity method of mn4wdrvvbk-concorde to arbitrary powers of two.
-/
namespace PrefixSquare

theorem Dense.drop {n z k : ℕ} (h : Dense (k+n) z) : Dense n (z/3^k) := by
  intro i hi
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  exact h _ (by omega)

theorem Dense.lower {n z : ℕ} (h : Dense n z) : 3^n ≤ 2*(z%3^n)+1 := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have h0 := h.head
    have ht := ih h.tail
    have hv := Nat.mod_add_div (z%(3*3^n)) 3
    rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at hv
    rw [pow_succ']
    omega

theorem pow_gap (s : ℕ) :
    ∃ a : ℕ, 3^(6*4^s)=1+(8*4^s)*(2*a+1) := by
  induction s with
  | zero => exact ⟨45,by decide⟩
  | succ s ih =>
    obtain ⟨a,ha⟩ := ih
    let q := 4^s
    let d := 2*a+1
    refine ⟨a+6*q*d^2+32*q^2*d^3+64*q^3*d^4,?_⟩
    rw [pow_succ 4 s,← mul_assoc 6, pow_mul,ha]
    unfold q d
    ring

theorem phase (s : ℕ) :
    2*(8*4^s) < 3^(6*4^s) := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [pow_succ 4 s, ← mul_assoc 6, pow_mul]
    have h : 0 < (4:ℕ)^s := by positivity
    have hp : 4 ≤ 3^(6*4^s) := by omega
    have h2 := Nat.pow_le_pow_left hp 3
    linarith only [Nat.mul_le_mul_right (3^(6*4^s)) h2,ih,
      show 0 < 3^(6*4^s) by positivity]

theorem window_quotient {z k M c : ℕ} (hc : c<2*M) :
    (2*M*z+c)/3^k = 2*M*(z/3^k)+(2*M*(z%3^k)+c)/3^k ∧
    (2*M*(z%3^k)+c)/3^k < 2*M := by
  have he : 2*M*z+c = 2*M*(z%3^k)+c + 3^k*(2*M*(z/3^k)) := by
    symm
    linear_combination 2*M * (Nat.mod_add_div z (3^k))
  have hp : 0<3^k := by positivity
  constructor
  · rw [he,Nat.add_mul_div_left _ _ hp,add_comm]
  · rw [Nat.div_lt_iff_lt_mul hp]
    have h := Nat.mul_le_mul_left (2*M) (Nat.mod_lt z hp)
    rw [Nat.mul_succ] at h
    omega

theorem one_block {M c k z : ℕ} (hc : c<2*M) (hk : 2*M < 3^k) (hd : Dense k z)
    (he : 3^k ∣ 2*M*z+c) :
    ∃ p, M ≤ p ∧ p < 2*M ∧ 2*M*(z%3^k)+c=3^k*p ∧
      (2*M*z+c)/3^k = 2*M*(z/3^k)+p := by
  obtain ⟨hq,hp⟩ := window_quotient (k:=k) (z:=z) hc
  have hdiv : 3^k ∣ 2*M*(z%3^k)+c := by
    have hm : z ≡ z%3^k [MOD 3^k] := (Nat.mod_modEq z _).symm
    exact (Nat.modEq_zero_iff_dvd.mp
      (((hm.mul_left (2*M)).add_right c).symm.trans (Nat.modEq_zero_iff_dvd.mpr he)))
  let p := (2*M*(z%3^k)+c)/3^k
  have hh : 2*M*(z%3^k)+c=3^k*p := (Nat.mul_div_cancel' hdiv).symm
  have hlo : M≤p := by
    by_contra! hn
    have ht := Nat.mul_le_mul_right M hd.lower
    have hl := Nat.mul_le_mul_left (3^k) hn
    rw [Nat.mul_succ] at hl
    linarith only [ht,hl,hh,hk,Nat.zero_le M,Nat.zero_le c]
  exact ⟨p,hlo,hp,hh,hq⟩

theorem no_odd_run {M c k z a : ℕ} (hc : c<2*M) (hk : 2*M < 3^k)
    (hf : 3^k=1+M*(2*a+1)) (hd : Dense (k+k) z)
    (he : 3^(k+k) ∣ 2*M*z+c) : (2*M*z+c)%2=0 := by
  have he1 := dvd_trans (pow_dvd_pow 3 (show k≤k+k by omega)) he
  obtain ⟨p,hp,hp',h1,hq⟩ := one_block hc hk (fun i hi => hd i (by omega)) he1
  have he2 : 3^k ∣ 2*M*(z/3^k)+p := by
    rw [← hq]
    obtain ⟨v,hv⟩ := he
    rw [pow_add,mul_assoc (3^k) (3^k)] at hv
    rw [hv,Nat.mul_div_cancel_left _ (by positivity : 0<3^k)]
    exact dvd_mul_right _ _
  obtain ⟨q,hv,hv',h2,_⟩ := one_block hp' hk hd.drop he2
  have ho : q%2=0 := by
    by_contra! hn
    obtain ⟨b,hb⟩ : ∃ b, q=2*b+1 := ⟨q/2,by omega⟩
    have heq : p + 2*M*(z/3^k%3^k) = q+M+2*M*(a*q+b) := by
      rw [show 3^k*q=(1+M*(2*a+1))*q by rw [hf]] at h2
      linarith only [h2,congrArg (fun n => M*n) hb]
    rcases le_or_gt (z/3^k%3^k) (a*q+b) with h|h
    · have := Nat.mul_le_mul_left (2*M) h
      omega
    · have hl := Nat.mul_le_mul_left (2*M) h
      rw [Nat.mul_succ] at hl
      omega
  have pair (A B u v : ℕ) (h : 2*A*u+B=3^k*v) (hv : v%2=0) : B%2=0 := by
    have hd : 2 ∣ 3^k*v := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hv) _
    rw [←h,mul_assoc 2 A u] at hd
    omega
  have hp2 := pair _ _ _ _ h2 ho
  have hc2 := pair _ _ _ _ h1 hp2
  rw [mul_assoc 2 M z]
  omega

end PrefixSquare
