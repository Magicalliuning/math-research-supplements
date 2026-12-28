import SharpResult

namespace HalfRuns
namespace Sharp

/-- At valuation two the offset parameter has exactly two possible
values. In particular the residue has a prescribed class at the other end. -/
theorem Branch.short {T A B : ℕ} (b : Branch T 9 A B) (ha : 3 ∣ A) :
    B=A+1 ∨ B+5=A := by
  have h := b.which
  have hb := b.not_zero
  omega

theorem minus_three {t X K : ℕ} (ht : 3≤t) (hx : 9 ∣ X) (hn : ¬27 ∣ X)
    (hm : MirrorDigits (3*t+1) X) (h : (3^t-1)^2*X ≡ K [MOD 3^(3*t+1)])
    (hk : K<2*(3^t)^2) :
    ((3:ℤ)^t-1 ∣ (K:ℤ)-3) ∨ ((3:ℤ)^t-1 ∣ (K:ℤ)+3) := by
  obtain ⟨B,b,he⟩ := minus_branch (by decide : 2≤2) ht hx hn hm h hk
  let A := X%3^t
  have ha : 3 ∣ A := (Nat.dvd_mod_iff (dvd_pow_self 3 (by omega : t≠0))).mpr
    ((by decide : 3 ∣ 9).trans hx)
  change (K:ℤ)=A+3^t*((B:ℤ)-2*A)+2*((3:ℤ)^t)^2 at he
  rcases b.short ha with hb|hb
  · left
    have hv : (B:ℤ)=A+1 := by omega
    exact ⟨2*3^t+3-A,by rw [he,hv];ring⟩
  · right
    have hv : (B:ℤ)=(A:ℤ)-5 := by omega
    exact ⟨2*3^t-3-A,by rw [he,hv];ring⟩

theorem plus_three {t X K M : ℕ} (ht : 3≤t) (hx : 9 ∣ X) (hn : ¬27 ∣ X)
    (hm : MirrorDigits (3*t+1) X) (h : (3^t+1)^2*X ≡ K [MOD 3^(3*t+1)])
    (hk : K<2*(3^t)^2) (hM : 2*M=3^t+1) :
    ((M:ℤ) ∣ (K:ℤ)-3) ∨ ((M:ℤ) ∣ (K:ℤ)+3) := by
  obtain ⟨B,J,hj,b,he⟩ := plus_branch (by decide : 2≤2) ht hx hn hm h hk
  let A := X%3^t
  have ha : 3 ∣ A := (Nat.dvd_mod_iff (dvd_pow_self 3 (by omega : t≠0))).mpr
    ((by decide : 3 ∣ 9).trans hx)
  change (K:ℤ)=A+3^t*((B:ℤ)+2*A)+((3:ℤ)^t)^2 at he
  have hM' : 2*(M:ℤ)=3^t+1 := by exact_mod_cast hM
  have ht' : (3:ℤ)^t=2*M-1 := by omega
  rcases b.short ha with hb|hb
  · left
    have hv : (B:ℤ)=(M:ℤ)-A-2 := by omega
    exact ⟨2*A+3*3^t-6,by rw [he,hv,ht'];ring⟩
  · right
    have hv : (B:ℤ)=(M:ℤ)-A+4 := by omega
    exact ⟨2*A+3*3^t+6,by rw [he,hv,ht'];ring⟩

end Sharp
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Sharp.Branch.short
#print axioms HalfRuns.Sharp.minus_three
#print axioms HalfRuns.Sharp.plus_three
