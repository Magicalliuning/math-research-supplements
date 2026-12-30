import SharpCore
import SharpExtract

namespace HalfRuns
namespace Sharp
open Tail

structure Branch (T R A B : ℕ) : Prop where
  v : 9≤R
  lo : R≤A
  hi : 2*A+R≤T
  which : (A≤B ∧ 6*B+3≤6*A+R) ∨ 2*B+R+1=2*A
  not_zero : B%3=1

theorem Face.to_branch {t e A B C D : ℕ} (f : Face t e A B C D) (he : A+C=2*B+2) :
    Branch (3^t) (3^e) A B := by
  obtain ⟨h1,h2,h3,h4⟩ := f.size
  have hC := f.mc 1 (by have := f.less;omega)
  have hB := f.mb 1 (by have := f.less;omega)
  exact ⟨h1,h2,h3,f.step he,by omega⟩

theorem minus_branch {t e X K : ℕ} (he : 2≤e) (ht : e<t) (hx : 3^e ∣ X) (hn : ¬3^(e+1) ∣ X)
    (hm : MirrorDigits (3*t+1) X) (h : (3^t-1)^2*X ≡ K [MOD 3^(3*t+1)])
    (hk : K<2*(3^t)^2) :
    ∃ B : ℕ, Branch (3^t) (3^e) (X%3^t) B ∧
      (K:ℤ)=(X%3^t:ℕ)+3^t*((B:ℤ)-2*(X%3^t:ℕ))+2*((3:ℤ)^t)^2 := by
  have h3 : 3 ∣ 3^t := dvd_pow_self _ (by omega)
  have ht1 : 1<3^t := Nat.one_lt_pow (by omega) (by decide)
  have hp := nonzero (by omega : ¬3 ∣ 3^t-1)
    (fun h' => hn ((pow_dvd_pow 3 (by omega : e+1≤3*t+1)).trans h')) h
  obtain ⟨A,B,C,D,f,ha,r,hr⟩ := extract he ht hx hn hm
  obtain ⟨z,hz⟩ := cast_residue h
  rw [Nat.cast_sub ht1.le,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at hz
  obtain ⟨w,hw⟩ := three_expand (by exact_mod_cast h3) hr hz
  obtain ⟨hs,hk'⟩ := f.minus (by exact_mod_cast hp) (by exact_mod_cast hk) hw
  rw [← ha]
  exact ⟨B,f.to_branch hs,hk'⟩

theorem plus_branch {t e X K : ℕ} (he : 2≤e) (ht : e<t) (hx : 3^e ∣ X) (hn : ¬3^(e+1) ∣ X)
    (hm : MirrorDigits (3*t+1) X) (h : (3^t+1)^2*X ≡ K [MOD 3^(3*t+1)])
    (hk : K<2*(3^t)^2) :
    ∃ B J : ℕ, 2*J+2*B+1=3^t ∧ Branch (3^t) (3^e) (X%3^t) J ∧
      (K:ℤ)=(X%3^t:ℕ)+3^t*((B:ℤ)+2*(X%3^t:ℕ))+((3:ℤ)^t)^2 := by
  have h3 : 3 ∣ 3^t := dvd_pow_self _ (by omega)
  have hp := nonzero (by omega : ¬3 ∣ 3^t+1)
    (fun h' => hn ((pow_dvd_pow 3 (by omega : e+1≤3*t+1)).trans h')) h
  obtain ⟨A,B,C,D,f,ha,r,hr⟩ := extract he ht hx hn hm
  obtain ⟨J,hJ,f'⟩ := f.flip
  obtain ⟨z,hz⟩ := cast_residue h
  push_cast at hz
  obtain ⟨w,hw⟩ := plus_expand (by exact_mod_cast h3) hr hz
  obtain ⟨hs,hk'⟩ := f'.plus hJ (by exact_mod_cast hp) (by exact_mod_cast hk) hw
  rw [← ha]
  exact ⟨B,J,hJ,f'.to_branch hs,hk'⟩

end Sharp
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Sharp.Face.to_branch
#print axioms HalfRuns.Sharp.minus_branch
#print axioms HalfRuns.Sharp.plus_branch
