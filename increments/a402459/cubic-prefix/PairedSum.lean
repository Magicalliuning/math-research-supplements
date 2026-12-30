import TernarySum

namespace PrefixSquare

/-- Digit plus a parity correction for the high quotient. -/
def charge (z v : ℕ) := z%3 + 2*((z/3+v)%2)

/-- Process two output trits with one root trit. -/
def paired : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | k+1,z,v => charge z (v/3) + charge (z/3) (v/3) + paired k (z/9) (v/3)

theorem carry (x y u c : ℕ) (hc : c≤1) :
    ∃ d : ℕ, d≤1 ∧ (x+y+c)/3=x/3+y/3+d ∧
      charge (x+y+c) u + d ≤ charge x u + charge y 0 + c := by
  let d := (x%3+y%3+c)/3
  have hi : d≤1 := by unfold d; omega
  have he : (x+y+c)/3=x/3+y/3+d := by unfold d; omega
  refine ⟨d,hi,he,?_⟩
  have aux (A B D : ℕ) : (A+B+D)%2 ≤ A%2+B%2+D := by omega
  have hmod : (x+y+c)%3 + 3*d = x%3+y%3+c := by unfold d; omega
  unfold charge
  rw [he,add_zero,show x/3+y/3+d+u=(x/3+u)+y/3+d by omega]
  linarith only [hmod,aux (x/3+u) (y/3) d]

theorem pair_add (n x y v : ℕ) :
    paired n (x+y) v ≤ paired n x v + paired n y 0 := by
  suffices aux : ∀ a b u c : ℕ, c≤1 →
      paired n (a+b+c) u ≤ paired n a u + paired n b 0 + c by
    simpa using aux x y v 0 (by decide)
  induction n with
  | zero => simp [paired]
  | succ n ih =>
    intro a b u c hc
    obtain ⟨d,hd,h1,h2⟩ := carry a b (u/3) c hc
    obtain ⟨e,he,h3,h4⟩ := carry (a/3) (b/3) (u/3) d hd
    have h5 := ih (a/9) (b/9) (u/3) e he
    have h9 (z : ℕ) : z/9=z/3/3 := by rw [Nat.div_div_eq_div_mul]
    rw [←h9,←h9] at h3
    rw [paired,paired,paired,Nat.zero_div,h9 (a+b+c),h1,h3]
    linarith only [h2,h4,h5]

theorem twice (z c : ℕ) (hc : c≤1) :
    ∃ d : ℕ, d≤1 ∧ (2*z+c)/3=2*(z/3)+d ∧ charge (2*z+c) 0 + d = 2*(z%3)+c := by
  let d := (2*(z%3)+c)/3
  have hi : d≤1 := by unfold d;omega
  have he : (2*z+c)/3=2*(z/3)+d := by unfold d;omega
  refine ⟨d,hi,he,?_⟩
  have hmod : (2*z+c)%3 + 3*d = 2*(z%3)+c := by unfold d;omega
  unfold charge
  rw [he,add_zero,show (2*(z/3)+d)%2=d by omega]
  linarith

theorem pair_even (n z : ℕ) : paired n (2*z) 0 ≤ 2*ds (2*n) z := by
  suffices aux : ∀ a c : ℕ, c ≤ 1 → paired n (2*a+c) 0 ≤ 2*ds (2*n) a + c by
    simpa using aux z 0 (by decide)
  induction n with
  | zero => simp [paired]
  | succ n ih =>
    intro a c hc
    obtain ⟨d,hd,h1,h2⟩ := twice a c hc
    obtain ⟨e,he,h3,h4⟩ := twice (a/3) d hd
    have h5 := ih (a/3/3) e he
    rw [paired,Nat.zero_div,show 2*(n+1)=2*n+1+1 by omega,ds,ds,
      show (2*a+c)/9=(2*a+c)/3/3 by rw [Nat.div_div_eq_div_mul],h1,h3]
    linarith only [h2,h4,h5]

theorem pair_small (n d : ℕ) (hd : d<3) : paired (n+1) (d^2) 0 ≤ d^2 := by
  have he : d^2<9 := by nlinarith
  have hz : paired n 0 0=0 := by
    clear he hd
    induction n with
    | zero => rfl
    | succ n ih => simp [paired,charge,ih]
  rw [paired,Nat.zero_div,Nat.div_eq_of_lt he,hz]
  unfold charge
  omega

theorem pair_sq (n V : ℕ) : paired n (V^2) V ≤ (ds (2*n) V)^2 := by
  induction n generalizing V with
  | zero => simp [paired]
  | succ n ih =>
    let v := V/3
    let d := V%3
    have he : d+3*v=V := Nat.mod_add_div V 3
    have hd : d<3 := Nat.mod_lt V (by decide)
    have hh : V^2 = 9*v^2 + 2*(3*d*v) + d^2 := by
      calc
        V^2 = (d+3*v)^2 := by rw [he]
        _ = _ := by ring
    have h9 : paired (n+1) (9*v^2) V=paired n (v^2) v := by
      rw [paired,Nat.mul_div_cancel_left _ (by decide : 0<9)]
      have hv : v^2%2=v%2 := by
        rw [Nat.pow_mod]
        have := Nat.mod_lt v (by decide : 0<2)
        rcases (by omega : v%2=0 ∨ v%2=1) with h|h <;> rw [h]
      change charge (9*v^2) v + charge (9*v^2/3) v + paired n (v^2) v = _
      unfold charge
      omega
    have hc := pair_even (n+1) (3*d*v)
    rw [show 2*(n+1)=2*n+1+1 by omega,mul_assoc 3 d v,ds,Nat.mul_div_cancel_left _ (by decide : 0<3),
      Nat.mul_mod_right,zero_add] at hc
    rw [← mul_assoc 3 d v] at hc
    have hm := scale d (2*n+1) v
    have hi := mono (show 2*n≤2*n+1 by omega) v
    have h0 := pair_add (n+1) (9*v^2+2*(3*d*v)) (d^2) V
    have h1 := pair_add (n+1) (9*v^2) (2*(3*d*v)) V
    rw [hh,show 2*(n+1)=2*n+1+1 by omega,ds]
    change _ ≤ (d+ds (2*n+1) v)^2
    linarith only [h0,h1,h9,hc,ih v,pair_small n d hd,
      Nat.pow_le_pow_left hi 2,hm]

end PrefixSquare
