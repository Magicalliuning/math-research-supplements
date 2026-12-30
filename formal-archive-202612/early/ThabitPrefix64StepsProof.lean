import ThabitPrefix64Replay

/-! The residue recurrence sends every genuine prime triple to one of the 28
exceptions in the checked interval table. -/
namespace ThabitPrefix64Steps
open ThabitNumber (thabitNumber)
open ThabitPrefix64Replay (passed pools stepCheck row_checked sizes)

abbrev remaining := ThabitPrefix64Replay.remaining

private abbrev Triple (n : ℕ) := (thabitNumber (n-1)).Prime ∧ (thabitNumber n).Prime ∧
    (9*2^(2*n-1)-1).Prime

private theorem survives {d n : ℕ} (hd : 0<d) (hd' : d<2^(n-1)) (hp : Triple n) : passed d n := by
  have cop {p : ℕ} (h : p.Prime) (big : d<p) : p.gcd d=1 :=
    h.coprime_iff_not_dvd.mpr (fun hdiv => (not_le_of_gt big) (Nat.le_of_dvd hd hdiv))
  have h₁ := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (Nat.sub_le n 1)
  have h₂ := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show n-1≤2*n-1 by omega)
  unfold passed; simp only [Bool.and_eq_true,beq_iff_eq]
  exact ⟨⟨cop hp.1 (by unfold thabitNumber; omega),cop hp.2.1 (by unfold thabitNumber; omega)⟩,
    cop hp.2.2 (by omega)⟩

private theorem stepCheck_sound {d k n x : ℕ} (hd : d ≠ 0) (hn : 7 < n)
    (hx : x ≡ thabitNumber (n-1) [MOD d]) (h : stepCheck d k n x=true) :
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

set_option exponentiation.threshold 132000 in
/-- In the first 65,536 exponents the verified divisor table leaves these candidates. -/
theorem prefix_candidates {n : ℕ} (hn : 7<n) (hu : n≤65536)
    (hp : (thabitNumber (n-1)).Prime ∧ (thabitNumber n).Prime ∧ (9*2^(2*n-1)-1).Prime) : n ∈ remaining := by
  have lo := ThabitPrefixFermat.witness_gt_32768 hn hp
  let j := (n-32769)/512
  let i := (n-32769)%512
  have hj : j<64 := by dsimp [j]; omega
  have hi : i<512 := Nat.mod_lt _ (by decide)
  have id : 32769+512*j+i=n := by dsimp [j,i]; omega
  have h1 := row_checked j hj
  let base := 32769+512*j
  have hs := sizes ⟨j,hj⟩
  have size : pools[j]! < 2^(base-1) := hs.2.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [base]; omega))
  have h2 := stepCheck_sound (d:=pools[j]!) (n:=base) (k:=512) (Nat.ne_of_gt hs.1)
    (by dsimp [base]; omega) (Nat.mod_modEq ..) h1 i hi (by simpa only [base,id] using hp) size
  simpa only [base,id] using h2

/-- A numerical lower bound obtained solely from proper divisors and the earlier prefix. -/
theorem witness_ge_33967 {n : ℕ} (hn : 7<n) (hp : Triple n) : 33967 ≤ n := by
  by_contra! h
  have hh := prefix_candidates hn (by omega) hp
  simp [remaining,ThabitPrefix64Replay.remaining] at hh
  omega

#print axioms prefix_candidates
end ThabitPrefix64Steps
