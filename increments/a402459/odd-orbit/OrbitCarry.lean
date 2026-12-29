import OddOrbit

namespace OddOrbit

/-- Read a high quotient through the part below a cut. -/
theorem read_point {M Y i j Q R : ℕ} (hm : 0<M) (hodd : M%2=1)
    (he : M*Y=R+3^(j+i)*Q) (hl : M*3^j+2*R < 2*M*(Y%3^j)+3^j) :
    M<2*point M Q i := by
  have hp : 0 < 3^j := by positivity
  have h1 : R+3^j*(3^i*Q)=M*(Y%3^j)+3^j*(M*(Y/3^j)) := by
    rw [pow_add] at he
    linarith only [he,congrArg (fun x => M*x) (Nat.mod_add_div Y (3^j))]
  have h2 : M*(Y/3^j) ≤ 3^i*Q := by
    by_contra! hf
    have hd := Nat.mul_le_mul_left (3^j) hf
    rw [Nat.mul_succ] at hd
    linarith only [hd,h1,hl,Nat.zero_le (3^j*M),hp]
  obtain ⟨p,hp'⟩ := Nat.exists_eq_add_of_le h2
  rw [hp'] at h1
  have h3 : R+3^j*p = M*(Y%3^j) := by linarith only [h1]
  have h4 : p<M := by
    by_contra! hf
    linarith only [h3,Nat.zero_le R,Nat.mul_le_mul_left (3^j) hf,
      Nat.mul_lt_mul_of_pos_left (Nat.mod_lt Y hp) hm]
  unfold point
  rw [hp',Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt h4]
  by_contra! hn
  have hd := Nat.mul_le_mul_left (3^j) (show 2*p+1≤M by omega)
  linarith only [hl,h3,hd]

theorem advance {Y M R k n : ℕ} (hd : ∀ i, k≤i → i<k+n → 1≤Y/3^i%3)
    (hl : M*3^k+2*R < 2*M*(Y%3^k)+3^k) (j : ℕ) (hj : k≤j) (ht : j≤k+n) :
    M*3^j+2*R < 2*M*(Y%3^j)+3^j := by
  induction j, hj using Nat.le_induction with
  | base => exact hl
  | succ j hj ih =>
    have he := Nat.mod_add_div (Y%(3^j*3)) (3^j)
    rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at he
    have h1 := Nat.mul_le_mul_left (3^j) (hd j hj ht)
    rw [mul_one] at h1
    have h2 : Y%3^j+3^j ≤ Y%(3^j*3) := by omega
    rw [pow_succ]
    linarith only [Nat.mul_le_mul_left (2*M) h2,ih (by omega), Nat.zero_le (3^j)]

/-- The trits *below* k are completely arbitrary. Only the next r+2t
positions of Y are assumed to have no zero. -/
theorem bound {D t r k Y : ℕ} (hd : D%2=1) (ht : D ∣ 3^t+1) (hr : D≤2*3^r)
    (h : ∀ i, k≤i → i<k+(r+t+t) → 1≤Y/3^i%3) :
    2*D^2*(Y%3^k)+3^k ≤ D^2*3^k+2*((D^2*Y)%3^(k+(r+t+t))) := by
  by_contra! hn
  let N := k+(r+t+t)
  let Q := (D^2*Y)/3^N
  let R := (D^2*Y)%3^N
  refine escape (a:=Q) hd ht hr ?_
  intro i hi
  let j := N-i
  have hj : k≤j := by unfold j N;omega
  have ht' : j≤N := by unfold j;omega
  have he : D^2*Y=R+3^(j+i)*Q := by
    rw [show j+i=N by unfold j N;omega]
    exact (Nat.mod_add_div _ _).symm
  exact read_point (Nat.pow_pos (by omega : 0<D)) (by rw [Nat.pow_mod,hd]) he (advance h hn j hj ht')

/-- If the input is legal up to this cut, apply the bound to its shift. -/
theorem shifted_bound {D t r k X Y L : ℕ} (hd : D%2=1) (ht : D ∣ 3^t+1)
    (hr : D≤2*3^r) (hl : k+(r+t+t)≤L) (he : 2*Y+1=2*X+3^L)
    (h : ∀ i<k+(r+t+t), X/3^i%3≤1) :
    3^k+2*D^2*(X%3^k) ≤ 2*((D^2*Y)%3^(k+(r+t+t))) + D^2 := by
  have aux (i : ℕ) (hi : i≤k+(r+t+t)) : 3^i+2*(X%3^i) ≤ 2*(Y%3^i)+1 := by
    have hs : 2*(X%3^i)<3^i := by
      induction i with
      | zero => simp [Nat.mod_one]
      | succ j ih =>
        have hm := Nat.mod_add_div (X%(3^j*3)) (3^j)
        rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at hm
        have := Nat.mul_le_mul_left (3^j) (h j hi)
        have := ih (by omega)
        rw [pow_succ]
        omega
    obtain ⟨a,ha⟩ := pow_dvd_pow 3 (hi.trans hl)
    have hodd : a%2=1 := by
      have h1 : 3^L%2=1 := by rw [Nat.pow_mod];simp
      have h2 : 3^i%2=1 := by rw [Nat.pow_mod];simp
      rw [ha,Nat.mul_mod,h2,one_mul,Nat.mod_mod] at h1
      exact h1
    have h3 : 2*(Y%3^i)+1+3^i*(2*(Y/3^i))=2*(X%3^i)+3^i*(2*(X/3^i)+a) := by
      rw [ha] at he
      linarith only [he,Nat.mod_add_div X (3^i),Nat.mod_add_div Y (3^i)]
    rcases lt_or_ge (2*(Y/3^i)) (2*(X/3^i)+a) with hh|hh
    · have hm := Nat.mul_le_mul_left (3^i) hh
      rw [Nat.mul_succ] at hm
      omega
    have hm := Nat.mul_le_mul_left (3^i) (show 2*(X/3^i)+a+1≤2*(Y/3^i) by omega)
    rw [mul_add _ _ 1,mul_one] at hm
    omega
  have hn (i : ℕ) (_h1 : k≤i) (h2 : i<k+(r+t+t)) : 1≤Y/3^i%3 := by
    have hm := Nat.mod_add_div (Y%(3^i*3)) (3^i)
    rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at hm
    have hv := aux (i+1) h2
    rw [pow_succ] at hv
    have := Nat.mod_lt Y (show 0<3^i by positivity)
    by_contra! hz
    rw [show Y/3^i%3=0 by omega,mul_zero] at hm
    omega
  linarith only [bound hd ht hr hn,Nat.mul_le_mul_left (D^2) (aux k (by omega))]

end OddOrbit
