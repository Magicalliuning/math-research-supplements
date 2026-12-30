import HighGrid
import SmoothSeed

namespace HalfRuns
namespace Tune

theorem grid_band {q a A J : ℕ} (h1 : 1250*q≤a) (h2 : a+1≤1300*q)
    (h3 : a*J<1000*q*A) (h4 : 1000*q*A<(a+1)*J) : Band A J := by
  have hh := Nat.mul_le_mul_right J h1
  have hh' := Nat.mul_le_mul_right J h2
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=250*q)
    nlinarith only [hh,h3]
  · apply Nat.lt_of_mul_lt_mul_left (a:=100*q)
    nlinarith only [hh',h4]

structure Slice (N p A J : ℕ) : Prop where
  down : N*A^2+8*p*A*J < 8*N*J^2+12*J^2
  up : 8*N*J^2 < N*A^2+8*p*A*J+12*J^2

theorem to_slice {N a p A J : ℕ} (hj : 0<J)
    (ha : a+1≤2*N) (hp : p≤N) (h1 : a*J<N*A) (h2 : N*A<(a+1)*J)
    (h3 : a^2+8*p*a<8*N^2) (h4 : 8*N^2≤(a+1)^2+8*p*(a+1)) :
    Slice N p A J := by
  have h5 := Nat.mul_le_mul_right J ha
  have h6 := Nat.mul_le_mul_right J hp
  have h7 : N*A+(a+1)*J+8*p*J≤12*N*J := by
    nlinarith only [h2,h5,h6]
  have h8 : N*A+a*J+8*p*J≤12*N*J := by
    nlinarith only [h7,hj]
  have h9 := Nat.mul_lt_mul_of_pos_right h3 (show 0<J^2 by positivity)
  have h10 := Nat.mul_le_mul_right (J^2) h4
  have h11 : N*A<a*J+J := by nlinarith only [h2]
  have h12 : (a+1)*J<N*A+J := by nlinarith only [h1]
  constructor
  · have ha' := Nat.mul_le_mul_right (N*A+a*J+8*p*J) h11.le
    have hb' := Nat.mul_le_mul_right J h8
    apply Nat.lt_of_mul_lt_mul_left (a:=N)
    nlinarith only [ha',hb',h9]
  · have hpos : 0<N*A+(a+1)*J+8*p*J := by positivity
    have ha' := Nat.mul_lt_mul_of_pos_right h12 hpos
    have hb' := Nat.mul_le_mul_right J h7
    apply Nat.lt_of_mul_lt_mul_left (a:=N)
    nlinarith only [ha',hb',h10]

theorem Slice.close {N A J u H x : ℕ} (b : Band A J)
    (hn : N≤H) (hh : 0<H) (s : Slice N (u+2) A J)
    (he : 8*A*J*x+A^2*H=8*J^2*H+(A^2+8*J^2)) :
    u*H<N*x ∧ N*x<(u+5)*H := by
  have ha := b.lo
  have hb := b.hi
  have h1 := Nat.mul_lt_mul_of_pos_right s.down hh
  have h2 := Nat.mul_lt_mul_of_pos_right s.up hh
  have h3 := congrArg (fun z : ℕ => N*z) he
  have h4 := Nat.mul_le_mul_right (J*H) (by omega : J≤A)
  have h5 := Nat.mul_le_mul_right N (Nat.pow_le_pow_left (by omega : A≤2*J) 2)
  have h6 := Nat.mul_le_mul_right (J^2) hn
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=8*A*J)
    nlinarith only [h1,h3,h4,Nat.zero_le (J^2*H),Nat.zero_le (N*A^2),Nat.zero_le (N*J^2)]
  · apply Nat.lt_of_mul_lt_mul_left (a:=8*A*J)
    nlinarith only [h2,h3,h4,h5,h6]

end Tune
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Tune.grid_band
#print axioms HalfRuns.Tune.to_slice
#print axioms HalfRuns.Tune.Slice.close
