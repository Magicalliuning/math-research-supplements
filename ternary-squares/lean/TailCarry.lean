import CoupledBlocks

namespace HalfRuns
/-!
Short return of a padded ternary rational. The carry is taken along the
actual finite word. No infinite expansion is used.
-/
namespace Tail

def carry (a b X j : ℕ) : ℕ := (b*(X%3^j)-a)/3^j

structure View (a b X L i : ℕ) : Prop where
  pos : 0<b
  start : a<3^i ∨ a≤b*(X%3^i)
  congr : b*X ≡ a [MOD 3^L]
  digits : MirrorDigits L X

theorem View.eqn {a b X L i j : ℕ} (h : View a b X L i) (hj : i≤j) (hl : j≤L) :
    b*(X%3^j)=a+3^j*carry a b X j := by
  have h1 : X%3^j ≡ X [MOD 3^j] := Nat.mod_mod _ _
  have h2 := (h1.mul_left b).trans (h.congr.of_dvd (pow_dvd_pow 3 hl))
  have hh : a≤b*(X%3^j) := by
    rcases h.start with ha|ha
    · have h3 := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0<3) hj)
      change b*(X%3^j)%3^j=a%3^j at h2
      rw [Nat.mod_eq_of_lt h3] at h2
      exact h2 ▸ Nat.mod_le _ _
    · have hh := Nat.mod_le (X%3^j) (3^i)
      rw [Nat.mod_mod_of_dvd X (pow_dvd_pow 3 hj)] at hh
      exact ha.trans (Nat.mul_le_mul_left _ hh)
  have hd := (Nat.modEq_iff_dvd' hh).mp h2.symm
  unfold carry
  rw [Nat.mul_div_cancel' hd,Nat.add_sub_of_le hh]

theorem View.small {a b X L i j : ℕ} (h : View a b X L i) (hj : i≤j) (hl : j≤L) :
    2*carry a b X j<b := by
  have h1 := Nat.mul_lt_mul_of_pos_left (h.digits j hl) h.pos
  have h2 := h.eqn hj hl
  apply lt_of_mul_lt_mul_left _ (by positivity : 0≤3^j)
  nlinarith only [h1,h2,Nat.zero_le a]

theorem View.read {a b X L i j t : ℕ} (h : View a b X L i)
    (hj : i≤j) (hl : j+t≤L) :
    carry a b X j+b*block X j t=3^t*carry a b X (j+t) := by
  have h1 := h.eqn hj (by omega : j≤L)
  have h2 := h.eqn (by omega : i≤j+t) hl
  rw [two_chunks X j t,pow_add] at h2
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^j)
  linear_combination h2 - h1

theorem View.step {a b X L i j t : ℕ} (h : View a b X L i)
    (hj : i≤j) (hl : j+t≤L) :
    carry a b X j ≡ 3^t*carry a b X (j+t) [MOD b] := by
  rw [← h.read hj hl]
  simp

theorem View.line {a b X L i j t : ℕ} (h : View a b X L i)
    (hj : i≤j) (hl : j+t+t≤L) (hs : (3^t)^2+1 ≡ 2*3^t [MOD b]) :
    carry a b X j+carry a b X (j+t+t)=2*carry a b X (j+t) := by
  have h0 := h.small hj (by omega : j≤L)
  have h1 := h.small (by omega : i≤j+t) (by omega : j+t≤L)
  have h2 := h.small (by omega : i≤j+t+t) hl
  have h3 := h.step hj (by omega : j+t≤L)
  have h4 := h.step (by omega : i≤j+t) hl
  have h5 := (h3.trans (h4.mul_left (3^t))).add_right (carry a b X (j+t+t))
  have h6 := hs.mul_right (carry a b X (j+t+t))
  rw [add_mul,one_mul,pow_two,mul_assoc,mul_assoc] at h6
  have h7 := h5.trans (h6.trans (h4.mul_left 2).symm)
  change (carry a b X j+carry a b X (j+t+t))%b=2*carry a b X (j+t)%b at h7
  rwa [Nat.mod_eq_of_lt (by omega : carry a b X j+carry a b X (j+t+t)<b),
    Nat.mod_eq_of_lt h1] at h7

theorem binary_line {k A B C : ℕ} (ha : MirrorDigits k A) (hb : MirrorDigits k B)
    (hc : MirrorDigits k C) (hs : A<3^k) (ht : B<3^k) (h : A+C=2*B) : A=B := by
  induction k generalizing A B C with
  | zero => rw [pow_zero] at hs ht; omega
  | succ k ih =>
    have hd {X : ℕ} (hm : MirrorDigits (k+1) X) : X%3≤1 := by
      simpa using mirror_iff.mp hm 0 (by omega)
    have h1 := hd ha
    have h2 := hd hb
    have h3 := hd hc
    have h4 : A%3=B%3 ∧ B%3=C%3 := by
      rcases show B%3=0 ∨ B%3=1 by omega with h5|h5 <;> omega
    have hh {X : ℕ} (hm : MirrorDigits (k+1) X) : MirrorDigits k (X/3) :=
      Coupled.suffix (s:=1) (r:=k) (by rw [add_comm]; exact hm)
    rw [pow_succ] at hs ht
    have := ih (hh ha) (hh hb) (hh hc) (by omega) (by omega) (by omega)
    omega

end Tail
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Tail.View.eqn
#print axioms HalfRuns.Tail.View.small
#print axioms HalfRuns.Tail.View.read
#print axioms HalfRuns.Tail.View.step
#print axioms HalfRuns.Tail.View.line
#print axioms HalfRuns.Tail.binary_line
