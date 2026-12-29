import Geometry

namespace RadicalCut

def block (X i r : ℕ) := X/3^i%3^r

/-- The alternatives handle the sign of the offset, including a full
initial block of zeros of X. -/
theorem difference {X z i d r : ℕ} (hz : X=z^2) (hd : 0<d) (hx : 3^(i+d)≤X)
    (h : block X i r=block X (i+d) r) :
    3^(i+d+r)∣X ∨ ∃ A B, 0<A ∧ 0<B ∧ B≤3^(i+d) ∧
      Signed A B (i+d+r) (3^d-1) z := by
  have hd' : 1<3^d := Nat.one_lt_pow hd.ne' (by decide)
  have hI : 0<(3:ℕ)^i := by positivity
  have hr : 0<(3:ℕ)^r := by positivity
  have hq : 0 < X/3^(i+d) := Nat.div_pos hx (by positivity)
  have ht : X/3^(i+d) < X/3^i := by
    have hx' := Nat.mul_div_le X (3^(i+d))
    rw [pow_add,mul_assoc] at hx'
    have : 3^d*(X/3^(i+d))≤X/3^i := (Nat.le_div_iff_mul_le hI).mpr (by rw [mul_comm,pow_add];exact hx')
    have := Nat.mul_lt_mul_of_pos_right hd' hq
    omega
  have hm := Nat.mod_add_div (X/3^i) (3^r)
  have hn := Nat.mod_add_div (X/3^(i+d)) (3^r)
  unfold block at h
  have hlt : X/3^(i+d)/3^r < X/3^i/3^r := by
    by_contra! hh
    have := Nat.mul_le_mul_left (3^r) hh
    omega
  obtain ⟨A,hA⟩ := Nat.exists_eq_add_of_le hlt.le
  have ha : 0<A := by omega
  have heq : X/3^i=X/3^(i+d)+3^r*A := by
    rw [hA,mul_add] at hm
    omega
  let S := 3^(i+d)
  let q := 3^d-1
  let u := 3^d*(X%3^i)
  let v := X%3^(i+d)
  have hu : u<S := by
    unfold u S
    rw [pow_add,mul_comm (3^i)]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hI) (by positivity)
  have hv : v<S := Nat.mod_lt _ (by positivity)
  have he : q*X+v=3^(i+d+r)*A+u := by
    have hp := Nat.mod_add_div X (3^i)
    rw [heq,pow_add 3 i d] at hp
    have hq' : q+1=3^d := by unfold q;omega
    have hj := Nat.mod_add_div X (3^(i+d))
    rw [pow_add] at hj
    unfold u v
    rw [pow_add (3:ℕ) (i+d),pow_add (3:ℕ) i]
    linarith only [congrArg (fun x => 3^d*x) hp,hj,congrArg (fun x => x*X) hq']
  have he' : q*z^2+v=3^(i+d+r)*A+u := by rwa [←hz]
  rcases lt_trichotomy u v with hlt|hequal|hgt
  · obtain ⟨B,hB⟩ := Nat.exists_eq_add_of_le hlt.le
    exact .inr ⟨A,B,ha,by omega,by change B≤S;omega,Or.inr (by change q*z^2+B=_;omega)⟩
  · left
    have hv' : 3^(i+d+r)∣q*X := ⟨A,by omega⟩
    have hn : ¬3∣q := by
      have := dvd_pow_self 3 hd.ne'
      unfold q
      omega
    exact ((Nat.prime_three.coprime_iff_not_dvd.mpr hn).pow_left _).dvd_of_dvd_mul_left hv'
  · obtain ⟨B,hB⟩ := Nat.exists_eq_add_of_le hgt.le
    exact .inr ⟨A,B,ha,by omega,by change B≤S;omega,Or.inl (by change _=q*z^2;omega)⟩

end RadicalCut
