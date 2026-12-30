import ThabitJointCertificate

/-! Proper-divisor certificates on consecutive intervals. The exceptions in a row
are recorded explicitly, and the first residue is recomputed from its exponent. -/
namespace ThabitIntervalSieve
open ThabitNumber (thabitNumber)

abbrev Triple (n : ℕ) := (thabitNumber (n-1)).Prime ∧ (thabitNumber n).Prime ∧
    (9*2^(2*n-1)-1).Prime

private def passed (d n : ℕ) : Bool :=
  (thabitNumber (n-1)).gcd d == 1 && (thabitNumber n).gcd d == 1 &&
    (9*2^(2*n-1)-1).gcd d == 1

private def stepCheck (remaining : List ℕ) (d : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, n, x =>
    (remaining.contains n || x.gcd d != 1 || (2*x+1).gcd d != 1 || (2*(x+1)^2-1).gcd d != 1) &&
      stepCheck remaining d k (n+1) ((2*x+1)%d)

private theorem survives {d n : ℕ} (hd : 0<d) (hd' : d<2^(n-1)) (hp : Triple n) : passed d n := by
  have cop {p : ℕ} (h : p.Prime) (big : d<p) : p.gcd d=1 :=
    h.coprime_iff_not_dvd.mpr (fun hdiv => (not_le_of_gt big) (Nat.le_of_dvd hd hdiv))
  have h₁ := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (Nat.sub_le n 1)
  have h₂ := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show n-1≤2*n-1 by omega)
  unfold passed; simp only [Bool.and_eq_true,beq_iff_eq]
  exact ⟨⟨cop hp.1 (by unfold thabitNumber; omega),cop hp.2.1 (by unfold thabitNumber; omega)⟩,
    cop hp.2.2 (by omega)⟩

private theorem stepCheck_sound {remaining : List ℕ} {d k n x : ℕ} (hd : d ≠ 0) (hn : 7 < n)
    (hx : x ≡ thabitNumber (n-1) [MOD d]) (h : stepCheck remaining d k n x=true) :
    ∀ i < k, Triple (n+i) → d < 2^(n-1) → n+i ∈ remaining := by
  induction k generalizing n x with
  | zero => simp
  | succ k ih =>
    rw [stepCheck,Bool.and_eq_true] at h
    have q : thabitNumber n=2*thabitNumber (n-1)+1 := (ThabitJointCertificate.thabit_values n hn).1
    have linear : 2*x+1 ≡ thabitNumber n [MOD d] := by rw [q]; exact (hx.mul_left 2).add_right 1
    intro i hi hp hsize
    cases i with
    | zero =>
      simp only [Nat.add_zero] at hp ⊢
      have p0 := survives (d:=d) (n:=n) (Nat.pos_of_ne_zero hd) hsize hp
      simp only [passed,Bool.and_eq_true,beq_iff_eq] at p0
      have h1 := hx.gcd_eq
      have h2 := linear.gcd_eq
      have th : 2*(thabitNumber (n-1)+1)^2-1 = 9*2^(2*n-1)-1 := by
        have orig := (ThabitJointCertificate.thabit_values n hn).2
        have e : 2*(thabitNumber (n-1)+1)^2=2*thabitNumber (n-1)*(thabitNumber (n-1)+2)+2 := by ring
        omega
      have positive (y : ℕ) : 1 ≤ 2*(y+1)^2 := by
        have hpos : 0 < 2*(y+1)^2 := by positivity
        omega
      have tmp := (((hx.add_right 1).pow 2).mul_left 2)
      have sub : 2*(x+1)^2-1 ≡ 9*2^(2*n-1)-1 [MOD d] := by
        rw [←th]; apply Nat.ModEq.add_right_cancel' 1
        simpa only [Nat.sub_add_cancel (positive _)] using tmp
      have h3 := sub.gcd_eq
      have accept := h.1
      simpa [h1,h2,h3,p0.1.1,p0.1.2,p0.2] using accept
    | succ i =>
      have next : (2*x+1)%d ≡ thabitNumber (n+1-1) [MOD d] := by
        simpa only [Nat.add_sub_cancel] using (Nat.mod_modEq ..).trans linear
      have size := hsize.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.sub_le n 1))
      have hp' : Triple ((n+1)+i) := by simpa only [Nat.add_assoc,Nat.add_comm 1 i,Nat.succ_eq_add_one] using hp
      have hh := ih (n:=n+1) (x:=(2*x+1)%d) (by omega) next h.2 i (by omega) hp' (by simpa only [Nat.add_sub_cancel] using size)
      simpa only [Nat.add_assoc,Nat.add_comm 1 i,Nat.succ_eq_add_one] using hh

/-- The modulus is smaller than every term in its row. The gcd checks are
satisfied if an explicitly exempted exponent or a common factor is found. -/
def rowTest (base width : ℕ) (data : ℕ × List ℕ) : Bool :=
  let d := data.1
  decide (0 < d ∧ d < 2^(base-1)) &&
    stepCheck data.2 d width base ((thabitNumber (base-1))%d)

theorem row_sound {base width n : ℕ} {data : ℕ × List ℕ}
    (h : rowTest base width data=true) (hb : 7<base)
    (lo : base ≤ n) (hi : n<base+width) (hp : Triple n) : n ∈ data.2 := by
  unfold rowTest at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hs,steps⟩ := h
  have size := of_decide_eq_true hs
  have eq : base+(n-base)=n := by omega
  have H := stepCheck_sound (remaining:=data.2) (d:=data.1) (k:=width) (n:=base)
    (Nat.ne_of_gt size.1) hb (Nat.mod_modEq ..) steps (n-base) (by omega) (by simpa only [eq] using hp) size.2
  simpa only [eq] using H

#print axioms row_sound
end ThabitIntervalSieve
