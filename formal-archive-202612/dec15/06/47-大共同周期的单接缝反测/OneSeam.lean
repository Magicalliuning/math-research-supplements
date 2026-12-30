import Mathlib

/-! Arithmetic parts of the long, single-defect phase construction. -/
namespace A402459.OneSeam

inductive Pair : ℕ → ℤ → ℤ → Prop where
  | nil : Pair 0 0 0
  | zero {n : ℕ} {a b : ℤ} : Pair n a b → Pair (n+1) (3*a) (3*b)
  | pos {n : ℕ} {a b : ℤ} : Pair n a b → Pair (n+1) (3*a+1) (3*b)
  | neg {n : ℕ} {a b : ℤ} : Pair n a b → Pair (n+1) (3*a) (3*b+1)

theorem balanced (n : ℕ) (v : ℤ) (hv : -(3^n:ℤ) < 2*v ∧ 2*v < 3^n) :
    ∃ a b : ℤ, Pair n a b ∧ v=a-b := by
  induction n generalizing v with
  | zero =>
    rw [pow_zero] at hv
    exact ⟨0,0,Pair.nil,by omega⟩
  | succ n ih =>
    rw [pow_succ] at hv
    obtain ⟨k,hk⟩ := (show Odd ((3:ℤ)^n) from (show Odd (3:ℤ) from ⟨1,rfl⟩).pow)
    rcases (show v%3=0 ∨ v%3=1 ∨ v%3=2 by omega) with h|h|h
    · obtain ⟨a,b,hab,he⟩ := ih (v/3) (by omega)
      exact ⟨_,_,Pair.zero hab,by omega⟩
    · obtain ⟨a,b,hab,he⟩ := ih (v/3) (by omega)
      exact ⟨_,_,Pair.pos hab,by omega⟩
    · obtain ⟨a,b,hab,he⟩ := ih (v/3+1) (by omega)
      exact ⟨_,_,Pair.neg hab,by omega⟩

theorem center (p q : ℤ) :
    (q+1)*p-(p-1)=p*q+1 ∧ (p-1)*q+(q+1)=p*q+1 := by
  constructor <;> ring

theorem distinct_marks (p q s k j : ℤ) (hc : IsCoprime p q)
    (hk : 1≤k) (hk' : k≤q) (hj : 1≤j) (hj' : j≤q)
    (he : q ∣ (k*p-s)-(j*p-s)) : k=j := by
  obtain ⟨u,v,hu⟩ := hc
  have hd : q ∣ k-j := by
    obtain ⟨t,ht⟩ := he
    refine ⟨u*t+v*(k-j), ?_⟩
    linear_combination -(k-j)*hu + u*ht
  rcases lt_trichotomy k j with h|h|h
  · have hd' : q ∣ j-k := by rw [← neg_sub]; exact dvd_neg.mpr hd
    have hs := Int.le_of_dvd (show 0 < j-k by omega) hd'
    omega
  · exact h
  · have hs := Int.le_of_dvd (show 0 < k-j by omega) hd
    omega

theorem nonrepeat (h d n : ℕ) (hj : 3 ≤ n)
    (hd : 3*h<5*d) (he : n*d≤h) : False := by
  have : 3*d ≤ n*d := Nat.mul_le_mul_right _ hj
  omega

theorem mod_period : (3:ℤ)^32 % 640=1 := by decide

theorem change (T F W dF dW : ℤ) :
    (T*(F+dF)-T^2+(T-1)/2-(T^2+1)*(W+dW))-
      (T*F-T^2+(T-1)/2-(T^2+1)*W)=T*dF-(T^2+1)*dW := by ring

theorem tune (M b : ℤ) (hm : M%2=0) (hb : b%2=1) :
    ∃ i : ℤ, 0 ≤ i ∧ i < 64 ∧ (M-2*b*i)%128=16 := by
  have hc : IsCoprime b (2:ℤ) := by
    exact ⟨1,-(b/2),by omega⟩
  have h₆ : IsCoprime b (64:ℤ) := by
    rw [show (64:ℤ)=2^6 by norm_num]
    exact hc.pow_right
  obtain ⟨u,v,he⟩ := h₆
  let w := (M-16)/2
  let i := (u*w)%64
  have e : b*i=w-64*(v*w+b*((u*w)/64)) := by
    dsimp [i]
    linear_combination w*he + b*(Int.emod_add_mul_ediv (u*w) 64)
  have hw : 2*w=M-16 := by dsimp [w]; omega
  refine ⟨i,Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide),?_⟩
  rw [mul_assoc,e]
  omega

theorem target_mod (M R : ℤ) (h : M%128=16) (hr : R%32=20) :
    M%16=0 ∧ (M/16)%8=1 ∧ (M+R)%4=0 ∧ ((M+R)/4)%8=1 := by omega

theorem target_three (W T H : ℤ) (hw : W%27=4) (ht : T%27=0) (ho : T%2=1) :
    (T*H+(T-1)/2-W)%27=9 := by
  have hz : (T*H)%27=0 := by rw [Int.mul_emod,ht]; norm_num
  omega

theorem local_countercheck (M : ℤ) (h : M%5=2) : ¬ ∃ x : ℤ, x^2=M := by
  rintro ⟨x,rfl⟩
  rw [pow_two, Int.mul_emod] at h
  have hl := Int.emod_nonneg x (show (5:ℤ)≠0 by decide)
  have hr := Int.emod_lt_of_pos x (show (0:ℤ)<5 by decide)
  interval_cases ex : x%5 <;> norm_num [ex] at h

theorem real_gap (z w e : ℝ) (hz : 1/3 ≤ z) (hw : 0<w) (hw' : w<1/100)
    (he : 0<e) (he' : e<1/100) : (e+w-1/2)^2 < 4*z*(z+1/2) := by
  have lo : 0 < e+w := by linarith
  have hi : 0 < 1-(e+w) := by linarith
  nlinarith [mul_pos lo hi, sq_nonneg z]

theorem bridge (c b s e w : ℝ) (hs : s^2=1) (hb : b^2=c^2+1/2)
    (he : e=1/2-w-2*s*c*b) : (e+w-1/2)^2=4*c^2*(c^2+1/2) := by
  rw [he]
  calc
    _ = 4*c^2*b^2*s^2 := by ring
    _ = _ := by rw [hs,hb]; ring

#print axioms balanced
#print axioms center
#print axioms distinct_marks
#print axioms nonrepeat
#print axioms mod_period
#print axioms change
#print axioms tune
#print axioms target_mod
#print axioms target_three
#print axioms local_countercheck
#print axioms real_gap
#print axioms bridge
end A402459.OneSeam
