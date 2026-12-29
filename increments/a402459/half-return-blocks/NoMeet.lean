import Cuts

namespace HalfRepeat

theorem force {n X k : ℕ} {D a b : ℤ} (f : Data n X D a b) (hk : 0<k)
    (hn : k<n) (hv : D^2 ∣ ((3:ℤ)^k-1)*b^2) : X/3^k%3=2 := by
  let c := back n X k D a b
  have hh : (3:ℤ)^k*c+b^2=D^2*(X%3^k:ℕ) := split_low f hn.le
  have hd : D^2 ∣ c+b^2 := by
    apply cancel (j:=k) (unit_sq f.unit)
    rw [show (3:ℤ)^k*(c+b^2) = D^2*(X%3^k:ℕ)+(3^k-1)*b^2 by linarith only [hh]]
    exact dvd_add (dvd_mul_right _ _) hv
  have hp : 0<b := f.small.1
  have h3 : 1<(3:ℤ)^k := by
    exact_mod_cast Nat.one_lt_pow hk.ne' (by decide : 1<(3:ℕ))
  have hc : 0<c+b^2 := by
    by_contra! h
    have hl := mul_le_mul_of_nonneg_left h (by omega : 0≤(3:ℤ)^k)
    have hv := mul_lt_mul_of_pos_right h3 (by positivity : 0<b^2)
    linarith only [hh,hl,hv,(scaled (X:=X) (i:=k) f.pos).1]
  have hs : c+b^2 = D^2 := by
    have ht : c<D^2 := (low_bounds f hn.le).2
    have hsmall := f.small
    have hu : b^2<D^2 := by nlinarith
    obtain ⟨r,hr⟩ := hd
    have h1 : 0<r := pos_of_mul_pos_right (by linarith only [hr,hc]) (sq_nonneg D)
    have h2 : r<2 := by
      by_contra! h
      have := mul_le_mul_of_nonneg_left h (sq_nonneg D)
      omega
    rw [hr,show r=1 by omega,mul_one]
  let d := X/3^k%3
  have hstep : c+D^2*(d:ℤ)=3*back n X (k+1) D a b := by
    have hx : ((X%3^(k+1):ℕ):ℤ) = (X%3^k:ℕ) + 3^k*(d:ℤ) := by
      have ha := Nat.mod_add_div (X%(3^k*3)) (3^k)
      rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,←pow_succ] at ha
      exact_mod_cast ha.symm
    have hz := split_low f (show k+1≤n by omega)
    rw [hx,pow_succ] at hz
    apply mul_left_cancel₀ (by positivity : (3:ℤ)^k ≠ 0)
    linear_combination hh-hz
  have hbb : (3:ℤ)∣b^2 := dvd_pow f.low (by decide)
  have hv : (3:ℤ)∣D^2*(1+(d:ℤ)) := by
    rw [show D^2*(1+(d:ℤ))=b^2+3*back n X (k+1) D a b by linarith only [hs,hstep]]
    exact dvd_add hbb (dvd_mul_right _ _)
  have h0 := unit_sq f.unit
  have ht : d<3 := Nat.mod_lt _ (by decide)
  change d=2
  rcases (show d=0 ∨ d=1 ∨ d=2 by omega) with h|h|h
  · rw [h] at hv;norm_num at hv;contradiction
  · rw [h] at hv;norm_num at hv;omega
  · exact h

theorem low_distinct {n X i j : ℕ} {D a b : ℤ} (f : Data n X D a b)
    (h : Legal n X) (hi : i<j) (hj : j<n) :
    back n X i D a b ≠ back n X j D a b := by
  intro he
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hi.le
  have h1 := split_low f (show i≤n by omega)
  have h2 := split_low f hj.le
  rw [← he,show (3:ℤ)^j=3^i*3^k by rw [hk,pow_add]] at h2
  have hd : D^2 ∣ ((3:ℤ)^k-1)*b^2 := by
    refine ⟨3^k*(X%3^i:ℕ)-(X%3^j:ℕ),?_⟩
    linear_combination (3:ℤ)^k*h1-h2
  have := force f (by omega : 0<k) (by omega) hd
  have := h k (by omega)
  omega

theorem high_distinct {n X i j : ℕ} {D a b : ℤ} (f : Data n X D a b)
    (h : Legal n X) (hi : i<j) (hh : n≤i) (hj : j<2*n) :
    front n X i D a ≠ front n X j D a := by
  intro he
  unfold front mark at he
  let k := j-i
  rw [show 2*n-i=2*n-j+k by omega,pow_add] at he
  have hd : D^2 ∣ ((3:ℤ)^k-1)*a^2 := by
    apply cancel (j:=2*n-j) (unit_sq f.unit)
    refine ⟨((X/3^i:ℕ):ℤ)-(X/3^j:ℕ),?_⟩
    linear_combination he
  have hp : (3:ℤ)^k%2=1 := by rcases pow8 k with h|h <;> omega
  obtain ⟨p,hp⟩ : ∃ p : ℤ,(3:ℤ)^k-1=2*p := ⟨3^k/2,by omega⟩
  have hb : D^2 ∣ ((3:ℤ)^k-1)*b^2 := by
    rw [hp] at hd ⊢
    rw [show 2*p*b^2=2*p*a^2+D^2*p by linear_combination p*f.norm]
    exact dvd_add hd (dvd_mul_right _ _)
  have := force f (by omega : 0<k) (by omega) hb
  have := h k (by omega)
  omega

theorem opposite {n X i j : ℕ} {D a b : ℤ} (f : Data n X D a b) (hi : i≤n) :
    back n X i D a b ≠ front n X j D a := by
  intro he
  have hi' := split_low f hi
  rw [he] at hi'
  unfold front mark at hi'
  apply cross_impossible f.pos f.norm (i+(2*n-j))
  refine ⟨(X%3^i:ℕ)+3^i*((X/3^j:ℕ):ℤ),?_⟩
  rw [pow_add]
  linear_combination hi'

end HalfRepeat
