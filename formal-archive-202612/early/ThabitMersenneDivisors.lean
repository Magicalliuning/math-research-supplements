import ThabitPrimeSieve

/-! Exact divisibility by a whole Mersenne number for coefficients of the form `2^j+1`. -/
namespace ThabitMersenneDivisors

private theorem reduce_pow (t : ℕ) (k : ℕ) :
    2^k ≡ 2^(k%t) [MOD 2^t-1] := by
  have pos := Nat.two_pow_pos t
  have per : (2:ℕ)^t ≡ 1 [MOD 2^t-1] := Nat.modEq_sub pos
  calc 2^k = 2^(k%t)*((2:ℕ)^t)^(k/t) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
       _ ≡ _ [MOD 2^t-1] := by simpa only [one_pow,mul_one] using (per.pow (k/t)).mul_left (2^(k%t))

private theorem top_residue {t : ℕ} (ht : 2≤t) (k : ℕ) : k%t=t-1 ↔ t∣k+1 := by
  have part := Nat.mod_add_div k t
  have bound := Nat.mod_lt k (by omega : 0<t)
  constructor
  · intro h; refine ⟨k/t+1,?_⟩; rw [Nat.mul_add,Nat.mul_one]; omega
  · intro h; have dv : t∣k%t+1 := by
      have eq : k+1=t*(k/t)+(k%t+1) := by omega
      rw [eq] at h; exact (Nat.dvd_add_iff_right (dvd_mul_right t (k/t))).mpr h
    have lower := Nat.le_of_dvd (by omega : 0<k%t+1) dv; omega

/-- Both binary digits must rotate to the highest residue position modulo `2^t-1`. -/
theorem iff_dvd {t : ℕ} (ht : 2≤t) (j e : ℕ) :
    2^t-1 ∣ (2^j+1)*2^e-1 ↔ t∣e+1 ∧ t∣j := by
  let A := (2:ℕ)^(e%t)
  let B := (2:ℕ)^((e+j)%t)
  let H := (2:ℕ)^(t-1)
  have double : (2:ℕ)^t=H+H := by
    dsimp [H]
    conv_lhs => rw [show t=(t-1)+1 by omega,pow_succ]
    omega
  have upper (k : ℕ) : 2^(k%t)≤H := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by have := Nat.mod_lt k (by omega : 0<t); omega)
  have a := upper e; have b := upper (e+j)
  have posA : 0<A := Nat.two_pow_pos _
  have posB : 0<B := Nat.two_pow_pos _
  have large : 2≤H := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 1≤t-1)
  have orig : (2^j+1)*2^e=2^e+(2:ℕ)^(e+j) := by rw [pow_add]; ring
  have congr : (2^j+1)*2^e ≡ A+B [MOD 2^t-1] := by rw [orig]; exact (reduce_pow t e).add (reduce_pow t (e+j))
  have pos := Nat.mul_pos (Nat.succ_pos ((2:ℕ)^j)) (Nat.two_pow_pos e)
  rw [←Nat.modEq_iff_dvd' pos]
  have trans : 1 ≡ (2^j+1)*2^e [MOD 2^t-1] ↔ 1 ≡ A+B [MOD 2^t-1] := ⟨fun h => h.trans congr, fun h => h.trans congr.symm⟩
  rw [trans]
  constructor
  · intro hm
    have dv : 2^t-1 ∣ A+B-1 := hm.dvd'
    have le := Nat.le_of_dvd (by omega : 0<A+B-1) dv
    change A≤H at a; change B≤H at b
    have e1 : A=H := by omega
    have e2 : B=H := by omega
    have rt1 : e%t=t-1 := Nat.pow_right_injective (by decide : 1<(2:ℕ)) e1
    have rt2 : (e+j)%t=t-1 := Nat.pow_right_injective (by decide : 1<(2:ℕ)) e2
    have h1 := (top_residue ht e).mp rt1
    have h2 := (top_residue ht (e+j)).mp rt2
    rw [show e+j+1=(e+1)+j by omega] at h2
    exact ⟨h1,(Nat.dvd_add_iff_right h1).mpr h2⟩
  · rintro ⟨he,hj⟩
    have both : t∣(e+j)+1 := by rw [show e+j+1=(e+1)+j by omega]; exact dvd_add he hj
    have e1 : A=H := by dsimp [A,H]; rw [(top_residue ht e).mpr he]
    have e2 : B=H := by dsimp [B,H]; rw [(top_residue ht (e+j)).mpr both]
    rw [e1,e2,←double]; exact (Nat.modEq_sub (Nat.two_pow_pos t)).symm

#print axioms iff_dvd
end ThabitMersenneDivisors
