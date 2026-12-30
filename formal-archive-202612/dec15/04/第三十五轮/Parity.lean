import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
namespace Parity35

theorem local_rank (n r k : ℕ) (hn : n=4 ∨ n=5)
    (hr : 2*r≤n+1) (hk : k+n≤r+5) : k≤3 := by omega

theorem line (center left right d : ℕ)
    (hc : 2*center≤3+1) (hl : left≤3) (hr : right≤3)
    (hd : d≤center+left+right) : d≤8 := by omega

theorem direct (s d e c t : ℕ) (hT : t≤25) (hs : 3*s≤t)
    (hc : c≤12) (hd : 9≤d) (he : d≤e) (hk : 2*e≤c+s)
    (hl : e+2*s≤t) :
    6≤s ∧ s≤8 ∧ d=9 ∧ e=9 := by omega

theorem block_extra (m d : ℕ) (hm : 3≤m) (hd : 2*d≤m) :
    d+2≤m := by omega

theorem first_triples (s t u : ℕ) (hs : 6≤s) (ht : t≤25)
    (hu : u+t≥3*s+9) : 2≤u := by omega

theorem next_triples (s t u : ℕ) (hs : 6≤s) (ht : t+3≤25)
    (hu : u+t≥3*s+9) : 5≤u := by omega

theorem collision (s t u : ℕ) (hs : 6≤s) (ht : t+5≤25)
    (hu : u+t≥3*s+9) (hb : u≤s) : False := by omega

theorem coeff {R : Type} [CommRing R] (x y z : R) :
    x+y-(z-(y-x))-(y-x)=x+y-z := by ring

theorem recover {R : Type} [CommRing R] (x y z : R) :
    (x+y-z)+(x+z-y)=2*x := by ring

theorem odd (a : ZMod 5) (h : a= -a) : a=0 := by
  have he : 2*a=0 := by linear_combination h
  have hi : (3:ZMod 5)*2=1 := by decide
  calc
    a=(3*2)*a := by rw [hi,one_mul]
    _=0 := by rw [mul_assoc,he,mul_zero]

theorem count_hessian (d r : ℕ) (hd : d≤8) (hr : r+2*d=48) :
    32≤r := by omega
#print axioms local_rank
#print axioms line
#print axioms direct
#print axioms block_extra
#print axioms first_triples
#print axioms next_triples
#print axioms collision
#print axioms coeff
#print axioms recover
#print axioms odd
#print axioms count_hessian
end Parity35
