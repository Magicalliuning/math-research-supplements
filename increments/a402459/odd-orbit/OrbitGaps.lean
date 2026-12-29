import OrbitWord
import Scaling

namespace OddOrbit

/-- No zero run of length r+2t+1 starting at s when D² fits below the cut,
or when the corresponding low input prefix is nonzero. -/
theorem gap {D t r s L X y : ℕ} (hd : D%2=1) (ht : D ∣ 3^t+1) (hr : D≤2*3^r)
    (hl : s+1+(r+t+t)≤L) (he : 2*y^2+1=2*X+3^L) (hb : ∀ i<L, X/3^i%3≤1)
    (hc : D^2≤3^s ∨ 0<X%3^(s+1)) :
    0 < (D*y)^2 / 3^s % 3^(1+(r+t+t)) := by
  have hu := shifted_bound hd ht hr hl he (fun i h => hb i (by omega))
  rw [←mul_pow] at hu
  by_contra! hz
  have ha := Nat.mod_add_div ((D*y)^2%(3^s*3^(1+(r+t+t)))) (3^s)
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,show
    (D*y)^2/3^s%3^(1+(r+t+t))=0 by omega,mul_zero,add_zero,←pow_add,←add_assoc] at ha
  rw [←ha,pow_succ (3:ℕ) s] at hu
  have hm := Nat.mod_lt ((D*y)^2) (by positivity : 0<3^s)
  rcases hc with hc|hc
  · omega
  · rw [pow_succ] at hc
    have hh := Nat.mul_le_mul_left (2*D^2) (show 1 ≤ X%(3^s*3) by omega)
    rw [mul_one] at hh
    omega

open PrefixSquare

theorem groups {m b N : ℕ} (h : ∀ i<N, 0<m/3^(i*b)%3^b) :
    N ≤ ds (N*b) m := by
  induction N with
  | zero => omega
  | succ n ih =>
    have h0 := ih (fun i hi => h i (by omega))
    have h1 := h n (by omega)
    have h2 : 0 < ds b (m/3^(n*b)) := by
      by_contra! hn
      exact h1.ne' (Nat.mod_eq_zero_of_dvd (no_digits (by omega)))
    rw [Nat.succ_mul,split]
    omega

theorem support {D t r s L X y : ℕ} (hd : D%2=1) (ht : D ∣ 3^t+1) (hr : D≤2*3^r)
    (he : 2*y^2+1=2*X+3^L) (hb : ∀ i<L, X/3^i%3≤1)
    (hc : D^2≤3^s ∨ 0<X%3^(s+1)) :
    (L-s)/(1+(r+t+t)) ≤ ds L (D*y)^2 := by
  let b := 1+(r+t+t)
  let N := (L-s)/b
  by_cases hs : L≤s
  · rw [Nat.sub_eq_zero_of_le hs,Nat.zero_div]
    omega
  have hn : s+N*b ≤ L := by
    have hm := Nat.div_mul_le_self (L-s) b
    unfold N
    omega
  have hg : N ≤ ds (N*b) ((D*y)^2/3^s) := by
    apply groups
    intro i hi
    have h1 : s+i*b+1+(r+t+t)≤L := by
      have := Nat.mul_le_mul_right b hi
      rw [Nat.succ_mul] at this
      change s+i*b+1+(r+t+t)≤L
      unfold b at *
      omega
    have hc' : D^2≤3^(s+i*b) ∨ 0<X%3^(s+i*b+1) := by
      rcases hc with hc|hc
      · exact Or.inl (hc.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      · right
        by_contra! hh
        have hm := Nat.mod_mod_of_dvd X (pow_dvd_pow 3 (show s+1≤s+i*b+1 by omega))
        rw [show X%3^(s+i*b+1)=0 by omega,Nat.zero_mod] at hm
        omega
    rw [Nat.div_div_eq_div_mul,←pow_add]
    exact gap hd ht hr h1 he hb hc'
  have hp := mono hn ((D*y)^2)
  rw [split] at hp
  have hq : ds L ((D*y)^2) ≤ ds L (D*y)^2 := by
    rw [sq,sq]
    exact mult _ _ _
  change N ≤ _
  omega

end OddOrbit
