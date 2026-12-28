import Widen

/-! The residual interval above the width, including both parities.
Written with OpenAI Codex. -/

namespace DenewadePair

private theorem splitArith {R N h u e : ℕ}
    (hj : N+(2*h+1)=R) (hd : 2*h+1 ≤ N)
    (he : e ≤ 1) (hu : R*u = (2*h+1)*(h+e)) :
    ∃ a, a ≤ N ∧ u ≤ 2*h+1 ∧ a+u=e+h ∧ (N-a)*(2*h+1) = N*((2*h+1)-u) := by
  have hub : u ≤ h+e := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < R)
    rw [hu]
    exact Nat.mul_le_mul_right _ (by omega)
  have ha : h+e-u ≤ N := by omega
  refine ⟨h+e-u,ha,by omega,by omega,?_⟩
  rw [Nat.sub_mul, Nat.mul_sub_left_distrib,Nat.sub_mul]
  rw [← hj,add_mul,mul_comm (2*h+1) (h+e),mul_comm (2*h+1) u] at hu
  omega

theorem lastEven {R N h u r : ℕ} (hj : N+(2*h+1)=R)
    (hd : 2*h+1 ≤ N) (hu : R*u = (2*h+1)*h) (hr : r=2*h+2*N+1) :
    Path (2*R+2*r+1+(N+u+(N+1))) R (stretch 1 (2*R+r)) := by
  obtain ⟨a,ha,hb,he,ht⟩ := splitArith (e:=0) hj hd (by omega) hu
  have hm := lastMatch (h := h) rfl hj hd ha hb he ht
  have h0 : stretch 0 (2*h+1) = stretch 1 (2*h) + pad 1 := by
    rw [show 2*h+1=1+2*h by omega,← cat 0 1 (2*h),add_comm]
    rfl
  rw [h0,← add_assoc] at hm
  have p : Path R (N+u) (alt (2*h+1+1) N + stretch 1 (2*h)) := ⟨1,hm⟩
  have q := symmetricAlt (R := R) (a := 2*h) (b := N+1) (by omega)
  refine compose p q (by omega) (by omega) (le_refl _) (by omega) (mul_comm _ _)
    (by omega) (le_refl _) (by omega) (mul_comm _ _) (by omega) ?_
  rw [add_comm (alt _ N),add_assoc, add_comm (alt _ N), interleaveOdd,
      join 1 (2*h+1) (2*h) (2*N+1) r (by omega) (by omega)]

theorem lastOdd {R N h u r : ℕ} (hj : N+(2*h+1)=R)
    (hd : 2*h+1 ≤ N) (hu : R*u = (2*h+1)*(h+1)) (hr : r+1=2*h+1+2*N) :
    Path (2*R+2*r+1+(N+u+(N-1))) R (stretch 1 (2*R+r)) := by
  obtain ⟨a,ha,hb,he,ht⟩ := splitArith (e:=1) hj hd (by omega) hu
  have hm := lastMatch (h := h) rfl hj hd ha hb he ht
  have p : Path R (N+u) (alt (2*h+1+1) N + stretch 1 (2*h+1)) :=
    ⟨0,by rw [pad_zero,add_zero];exact hm⟩
  have q := symmetricAlt (R := R) (a := 2*h+1+1) (b := N-1) (by omega)
  refine compose p q (by omega) (by omega) (le_refl _) (by omega) (mul_comm _ _)
    (by omega) (le_refl _) (by omega) (mul_comm _ _) (by omega) ?_
  have hi := interleaveOdd (2*h+1+1) (N-1)
  rw [show N-1+1=N by omega] at hi
  rw [add_comm (alt _ N),add_assoc,hi,
    join 1 (2*h+1+1) (2*h+1) (2*(N-1)+1) r (by omega) (by omega)]

theorem complement {R r s t : ℕ} (h0 : 0 < R) (he : r+s+1=2*R)
    (hr : R ≤ r) (ht : r*(r+1)=2*(R*t)) :
    ∃ u, s*(s+1)=2*(R*u) ∧ t=u+(r-s) := by
  have hb : s ≤ r := by omega
  have hx : r*(r+1)=2*(R*(r-s))+s*(s+1) := by
    rw [← mul_assoc,← he,Nat.mul_sub_left_distrib]
    have hle := Nat.mul_le_mul_left (r+s+1) hb
    have haux : (r+s+1)*r - (r+s+1)*s + (r+s+1)*s = (r+s+1)*r :=
      Nat.sub_add_cancel hle
    nlinarith
  have hy : r-s ≤ t := by
    apply Nat.le_of_mul_le_mul_left _ h0
    omega
  refine ⟨t-(r-s),?_,by omega⟩
  rw [Nat.mul_sub_left_distrib]
  omega

theorem largeCase {R r t : ℕ} (hR : 0 < R) (hr : R ≤ r) (hrr : r < 2*R)
    (ht : r*(r+1)=2*(R*t)) :
    Path (2*R+2*r+1+t) R (stretch 1 (2*R+r)) := by
  let s := 2*R-r-1
  have he : r+s+1=2*R := by unfold s;omega
  have hs : s < R := by omega
  obtain ⟨u,hu,hut⟩ := complement hR he hr ht
  by_cases h : R ≤ 2*s+1
  · let d := R-s-1
    have hd : d+s+1=R := by unfold d;omega
    have q := symmetricRun (h := d) (R := R) (by omega)
    have hv : ((s+1)/2)*(2*(s/2)+1)=R*u := by have := smallValue s; omega
    have hsum : t=u+(2*d+1) := by omega
    rw [hsum]
    refine compose (smallRun s) q hR (by omega) (by omega) (by omega) hv
      (by omega) (le_refl _) (by omega) (mul_comm _ _) (by omega) ?_
    exact join 1 (R-d) s (2*d+1) r (by omega) (by omega)
  · let a := s/2
    let N := R-(2*a+1)
    have ha : 2*a ≤ s ∧ s ≤ 2*a+1 := by unfold a;omega
    have hj : N+(2*a+1)=R := by unfold N;omega
    have hd : 2*a+1 ≤ N := by omega
    rcases (show s=2*a ∨ s=2*a+1 by omega) with h0 | h1
    · have hmul : R*u=(2*a+1)*a := by rw [h0] at hu; nlinarith
      rw [show t=N+u+(N+1) by omega]
      exact lastEven hj hd hmul (by omega)
    · have hmul : R*u=(2*a+1)*(a+1) := by rw [h1] at hu; nlinarith
      rw [show t=N+u+(N-1) by omega]
      exact lastOdd hj hd hmul (by omega)

end DenewadePair
