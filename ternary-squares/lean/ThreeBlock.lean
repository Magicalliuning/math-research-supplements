import ThreeStep

namespace HalfRuns
namespace Tail

theorem four_parts (X t : ℕ) :
    ∃ r : ℕ, X=X%3^t+3^t*block X t t+(3^t)^2*block X (t+t) t+
      (3^t)^3*block X (t+t+t) 1+3*(3^t)^3*r := by
  refine ⟨X/3^(t+t+t+1),?_⟩
  have hh := Nat.mod_add_div X (3^(t+t+t+1))
  rw [two_chunks X (t+t+t) 1,two_chunks X (t+t) t,two_chunks X t t,
    pow_add 3 (t+t+t),pow_add 3 (t+t),pow_add 3 t] at hh
  rw [pow_add 3 (t+t+t),pow_add 3 (t+t),pow_add 3 t]
  linear_combination hh.symm

/-- A nonzero small residue of the square of a repunit multiplier is
impossible for a legal 3t+1 prefix ending in zero. -/
theorem three_forbidden {t X K : ℕ} (ht : 0<t) (hx : 3 ∣ X)
    (hm : MirrorDigits (3*t+1) X) (hk : 0<K) (hk' : K≤(3^t-1)^2)
    (h : (3^t-1)^2*X ≡ K [MOD 3^(3*t+1)]) : False := by
  let T := 3^t
  let A := X%3^t
  let B := block X t t
  let C := block X (t+t) t
  let D := block X (t+t+t) 1
  have ht1 : 1<T := Nat.one_lt_pow ht.ne' (by decide)
  have ht3 : 3 ∣ T := dvd_pow_self 3 ht.ne'
  have ht4 : (3:ℕ)^(3*t+1)=3*T^3 := by rw [pow_succ',mul_comm 3 t,pow_mul]
  have ha : MirrorDigits t A := by
    intro i hi
    dsimp [A]
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hi)]
    exact hm i (by omega)
  have hb : MirrorDigits t B := Coupled.mirror_block hm (by omega : t+t≤3*t+1)
  have hc : MirrorDigits t C := Coupled.mirror_block hm (by omega : (t+t)+t≤3*t+1)
  have hA : 2*A<T := hm t (by omega)
  have hB : 2*B<T := block_small hm (by omega : t+t≤3*t+1)
  have hC : 2*C<T := block_small hm (by omega : (t+t)+t≤3*t+1)
  have hD : D≤1 := by
    have h1 : 2*D<3^1 := block_small hm (by omega : (t+t+t)+1≤3*t+1)
    omega
  have hA3 : 3 ∣ A := by
    have h0 : A ≡ X [MOD T] := Nat.mod_mod _ _
    exact Nat.modEq_zero_iff_dvd.mp ((h0.of_dvd ht3).trans (Nat.modEq_zero_iff_dvd.mpr hx))
  obtain ⟨r,hr⟩ := four_parts X t
  have he : (X:ℤ)=A+(T:ℤ)*B+(T:ℤ)^2*C+(T:ℤ)^3*D+3*(T:ℤ)^3*r := by
    exact_mod_cast hr
  rw [ht4,Nat.modEq_iff_dvd] at h
  obtain ⟨z,hz⟩ := h
  have ht0 : 1≤T := ht1.le
  change (K:ℤ)-(((T-1)^2*X:ℕ):ℤ)=↑(3*T^3:ℕ)*z at hz
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub ht0,Nat.cast_one,Nat.cast_mul,Nat.cast_pow T 3,
    Nat.cast_ofNat] at hz
  have ht' : ((T:ℤ)-1)^2*X=K+3*(T:ℤ)^3*(-z) := by linarith only [hz]
  obtain ⟨w,hw⟩ := three_expand (by exact_mod_cast ht3) he ht'
  have hk2 : (K:ℤ)≤((T:ℤ)-1)^2 := by
    rw [← Nat.cast_one (R:=ℤ),← Nat.cast_sub ht0,← Nat.cast_pow]
    exact_mod_cast hk'
  rcases line_case (by exact_mod_cast ht1) (by omega) (by exact_mod_cast hA)
      (by omega) (by exact_mod_cast hB) (by omega) (by exact_mod_cast hC)
      (by omega) hk2 hw with hh|hh
  · have h1 := binary_line ha hb hc (by change A<T; omega) (by change B<T; omega)
      (by exact_mod_cast hh.1)
    omega
  · exact offset_trit (by exact_mod_cast hA3) (by omega) (by omega) hh.1 hh.2

/-- Exact trit threshold. No need to assume a shorter true window. -/
theorem three_first {L x y t K : ℕ} (hw : SFAWindow L x y) (ht : 0<t)
    (hl : 3*t+1≤L) (hk : 0<K) (hk' : K≤(3^t-1)^2)
    (h : (3^t-1)^2*x^2 ≡ K [MOD 3^(3*t+1)]) : SFAFirst L (x^2) := by
  apply window_first hw
  intro hm
  have hx : 3 ∣ x^2 := (by decide : 3 ∣ 9).trans (window_bottom (by omega) hw)
  exact three_forbidden ht hx (fun i hi => hm i (by omega)) hk hk' h

end Tail
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Tail.four_parts
#print axioms HalfRuns.Tail.three_forbidden
#print axioms HalfRuns.Tail.three_first
