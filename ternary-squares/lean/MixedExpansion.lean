import CoupledBlocks
import BlockCarry

namespace HalfRuns
/-!
Quadratic expansions in the block base T. There is no assumption that the
longer length is a multiple of the shorter one.
-/
namespace Mixed

def weight (a T : ℤ) : ℤ := 1+2*a*T+a*(2*a+1)*T^2

def Jet (m T A R Z : ℤ) : Prop :=
  8*Z ≡ 8*A+8*T*(A+m*R)+T^2*(4*(m^2+2)*A+12*m*R-m^2) [ZMOD T^3]

theorem inverse (a T : ℤ) :
    (T-1)^2*weight a T*weight (1-a) T ≡ 1 [ZMOD T^3] := by
  let S := 8*a*(1-a)
  let R := a*(1-a)*(4*a*(1-a)+3)
  apply Int.modEq_iff_dvd.mpr
  refine ⟨(4-S)+(2*S-3-R)*T+(2*R-S)*T^2-R*T^3,?_⟩
  dsimp [weight,S,R]
  ring

theorem other_factor {x y z w T a : ℤ} (hs : 2*y^2+1=2*x^2+T)
    (hl : 2*(w-z)*(w+z) ≡ -1 [ZMOD T^3])
    (ha : (w-z)^2 ≡ (y-x)^2*weight a T [ZMOD T^3]) :
    (w+z)^2 ≡ (y+x)^2*weight (1-a) T [ZMOD T^3] := by
  let A := (y-x)^2*weight a T
  let B := (y+x)^2*weight (1-a) T
  have hprod : 2*(y-x)*(y+x) = T-1 := by linear_combination hs
  have h1 : 4*(w-z)^2*B ≡ 1 [ZMOD T^3] := by
    refine ((ha.mul_left 4).mul_right B).trans ?_
    change 4*A*B ≡ _ [ZMOD T^3]
    rw [show 4*A*B=(2*(y-x)*(y+x))^2*weight a T*weight (1-a) T by dsimp [A,B]; ring,
      hprod]
    exact inverse a T
  have h2 : 4*(w-z)^2*(w+z)^2 ≡ 1 [ZMOD T^3] := by
    rw [show 4*(w-z)^2*(w+z)^2=(2*(w-z)*(w+z))^2 by ring]
    simpa using hl.pow 2
  have h3 := (h1.mul_left ((w+z)^2)).symm
  have h4 := h2.mul_left B
  rw [mul_one,show (w+z)^2*(4*(w-z)^2*B) = B*(4*(w-z)^2*(w+z)^2) by ring] at h3
  rw [mul_one] at h4
  exact h3.trans h4

theorem factor_jet {x y z w T a : ℤ} (hs : 2*y^2+1=2*x^2+T)
    (hl : 2*(w-z)*(w+z) ≡ -1 [ZMOD T^3])
    (ha : (w-z)^2 ≡ (y-x)^2*weight a T [ZMOD T^3]) :
    Jet (1-2*a) T (x^2) (x*y) (z^2) := by
  have h1 := (((ha.add (other_factor hs hl ha)).sub hl).mul_left 2)
  rw [show 2*((w-z)^2+(w+z)^2-2*(w-z)*(w+z))=8*z^2 by ring] at h1
  unfold Jet
  refine h1.trans ?_
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-((1-2*a)^2+2),?_⟩
  unfold weight
  linear_combination -(2+2*T+((1-2*a)^2+2)*T^2)*hs

theorem carry {N : ℕ} {m A R a B C : ℤ}
    (ht : 0 < N) (hc : N.Coprime 8) (ha : 0 ≤ a) (ha1 : a<N)
    (hA : 0 ≤ A) (hA1 : A<N)
    (hj : Jet m N A R (a+N*B+(N:ℤ)^2*C)) :
    a=A ∧ ∃ l : ℤ, A+m*R-B=N*l ∧
      8*C+m^2 ≡ 4*(m^2-1)*A+12*B+8*l [ZMOD N] := by
  let T := (N:ℤ)
  let W := 4*(m^2+2)*A+12*m*R-m^2
  have ht' : T ≠ 0 := by dsimp [T]; omega
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hj
  have h0 : 8*(A-a)+T*8*(A+m*R-B)+T^2*(W-8*C)=T^3*k := by
    dsimp [T,W]
    linear_combination hk
  have h1 : T ∣ 8*(A-a) :=
    ⟨T^2*k-8*(A+m*R-B)-T*(W-8*C),by linear_combination h0⟩
  have h2 : a ≡ A [ZMOD N] :=
    Int.modEq_iff_dvd.mpr (cast_coprime_cancel hc (by simpa using h1))
  have he : a=A := by
    change a%N=A%N at h2
    rwa [Int.emod_eq_of_lt ha ha1, Int.emod_eq_of_lt hA hA1] at h2
  rw [he] at h0
  have h3 : 8*(A+m*R-B)=T*(T*k-(W-8*C)) := by
    apply mul_left_cancel₀ ht'
    linear_combination h0
  have hd : T ∣ 8*(A+m*R-B) := ⟨_,h3⟩
  obtain ⟨l,hl⟩ := cast_coprime_cancel (t:=A+m*R-B) hc (by simpa using hd)
  change A+m*R-B=T*l at hl
  have h4 : W-8*C+8*l=T*k := by
    apply mul_left_cancel₀ ht'
    linear_combination h3 - 8*hl
  refine ⟨he,l,hl,Int.modEq_iff_dvd.mpr ⟨k-12*l,?_⟩⟩
  change _=T*(k-12*l)
  dsimp [W] at h4
  linear_combination h4-12*hl

end Mixed
namespace Mixed

structure Legal (n A R : ℕ) (m : ℤ) (B C : ℕ) (l : ℤ) : Prop where
  hA : MirrorDigits n A
  hB : MirrorDigits n B
  hC : MirrorDigits n C
  bsmall : 2*B < 3^n
  csmall : 2*C < 3^n
  second : (A:ℤ)+m*R-B=3^n*l
  third : 8*(C:ℤ)+m^2 ≡ 4*(m^2-1)*A+12*B+8*l [ZMOD 3^n]

theorem blocks {n L Z A R : ℕ} {m : ℤ} (hl : 3*n ≤ L) (hA : A<3^n)
    (hj : Jet m (3^n) A R Z) (hm : MirrorDigits L Z) :
    ∃ B C : ℕ, ∃ l : ℤ, Legal n A R m B C l := by
  let a := Z%3^n
  let B := block Z n n
  let C := block Z (2*n) n
  have ht : Z%3^(3*n)=a+3^n*B+(3^n)^2*C := by
    rw [show 3*n=2*n+n by omega,two_chunks,
      show 2*n=n+n by omega,two_chunks,← two_mul, mul_comm 2 n, pow_mul]
    dsimp [C]
    rw [mul_comm n 2]
  have hz : (Z:ℤ) ≡ (a:ℤ)+((3^n:ℕ):ℤ)*B+((3^n:ℕ):ℤ)^2*C [ZMOD ((3^n:ℕ):ℤ)^3] := by
    have hk : Z ≡ a+3^n*B+(3^n)^2*C [MOD (3^n)^3] := by
      rw [← pow_mul,mul_comm n 3,← ht]
      exact (Nat.mod_mod _ _).symm
    have hd := Nat.modEq_iff_dvd.mp hk
    push_cast at hd
    apply Int.modEq_iff_dvd.mpr
    push_cast
    exact hd
  have hj' : Jet m ((3^n:ℕ):ℤ) A R ((a:ℤ)+((3^n:ℕ):ℤ)*B+((3^n:ℕ):ℤ)^2*C) := by
    refine (hz.symm.mul_left 8).trans ?_
    unfold Jet at hj
    push_cast
    exact hj
  have hc : Nat.Coprime (3^n) 8 := (by decide : Nat.Coprime 3 8).pow_left n
  have ha : a<3^n := Nat.mod_lt Z (by positivity)
  obtain ⟨he,l,hb,hd⟩ := carry (N:=3^n) (by positivity) hc (by omega) (by omega)
    (by omega) (by omega) hj'
  have he' : a=A := by omega
  have hma : MirrorDigits n A := by
    rw [← he']
    intro t htt
    dsimp [a]
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 htt)]
    exact hm t (by omega)
  push_cast at hb hd
  have hl_add : 2*n+n≤L := by omega
  exact ⟨B,C,l,hma,Coupled.mirror_block hm (by omega : n+n≤L),
    Coupled.mirror_block hm hl_add,block_small hm (by omega : n+n≤L),
    block_small hm hl_add,hb,hd⟩

theorem from_windows {n L x y z w : ℕ} {a : ℤ} (hs : SFAWindow n x y)
    (hl : 3*n≤L) (hw : SFAWindow L z w)
    (ha : ((w:ℤ)-z)^2 ≡ ((y:ℤ)-x)^2*weight a (3^n) [ZMOD 3^(3*n)])
    (hm : MirrorDigits L (z^2)) :
    ∃ B C : ℕ, ∃ l : ℤ, Legal n (x^2) (x*y) (1-2*a) B C l := by
  have he : 2*(w:ℤ)^2+1=2*(z:ℤ)^2+3^L := by exact_mod_cast hw.1
  have hp : 2*((w:ℤ)-z)*(w+z) ≡ -1 [ZMOD 3^(3*n)] := by
    apply Int.modEq_iff_dvd.mpr
    rw [show -1-2*((w:ℤ)-z)*(w+z)=-(3^L) by linear_combination -he]
    exact dvd_neg.mpr (pow_dvd_pow 3 hl)
  rw [mul_comm 3 n,pow_mul] at hp ha
  have hjs := factor_jet (x:=(x:ℤ)) (y:=(y:ℤ)) (by exact_mod_cast hs.1) hp ha
  exact blocks hl (by have := hs.2.1; omega) (by push_cast; exact hjs) hm

end Mixed
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Mixed.inverse
#print axioms HalfRuns.Mixed.other_factor
#print axioms HalfRuns.Mixed.factor_jet
#print axioms HalfRuns.Mixed.carry
#print axioms HalfRuns.Mixed.blocks
#print axioms HalfRuns.Mixed.from_windows
