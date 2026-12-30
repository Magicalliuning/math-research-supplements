import OddSet

/-!
# Common fibbinary multipliers for odd numbers four apart

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
This develops the carry method of @drdedge and @IvanTrendafilov
used in lefttosolve2/open-math-agents #373742 (A269363) and the
earlier A266191 odd-set reduction #400984.
Source: https://github.com/lefttosolve2/open-math-agents/blob/58488610d189373b2ea10f99860b86b07f22493d/proofs/oeis-a269363.R2.H1.lean
Adapted portions are under the upstream Apache 2.0 license.

For n=m+4=6k+5 the two endpoints -2k and 2k+1 of the old carry
interval both went to -k. Remove 2k+1 and redirect its predecessor
2k-1 to k+1. The inverse digit operation appends 010 and 001,
respectively. The restricted interval now admits a permutation in all
odd classes. This removes the mod-6 exception, not just for a fixed
range. The small witnesses are checked directly by the kernel.
-/

namespace Odd266.Four
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R1_H2_R1

private lemma mulFour {a : ℕ} (ha : IsFibbinary a) : IsFibbinary (4*a) :=
  (fib_scale a 2).mpr ha |> fun h => by rwa [show a*2^2 = 4*a by ring] at h

private lemma mulFourAdd {a : ℕ} (ha : IsFibbinary a) : IsFibbinary (4*a+1) := by
  rw [add_comm]
  exact fib_join (r := 2) (x := 1) (by unfold IsFibbinary;decide) ha (by decide)

private def P (n m : ℕ) (c : ℤ) : Prop :=
  ∃ a b : ℕ, IsFibbinary a ∧ IsFibbinary b ∧ (n : ℤ)*a+c=(m : ℤ)*b

variable {n m : ℕ} {c : ℤ}

private lemma twice (h : P n m c) : P n m (2*c) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  refine ⟨2*a,2*b,(fib_double _).mpr ha,(fib_double _).mpr hb,?_⟩
  push_cast
  linear_combination 2*e

private lemma leftOne (h : P n m c) : P n m (4*c-n) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  refine ⟨4*a+1,4*b,mulFourAdd ha,mulFour hb,?_⟩
  push_cast
  linear_combination 4*e

private lemma rightOne (h : P n m c) : P n m (4*c+m) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  refine ⟨4*a,4*b+1,mulFour ha,mulFourAdd hb,?_⟩
  push_cast
  linear_combination 4*e

private lemma bothOne (eq : n=m+4) (h : P n m (c+1)) : P n m (4*c) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  refine ⟨4*a+1,4*b+1,mulFourAdd ha,mulFourAdd hb,?_⟩
  subst n
  push_cast at e ⊢
  linear_combination 4*e

private def turn (n m : ℕ) (z : ℤ) : ℤ :=
  if 3*z+8 = n then ((n:ℤ)+1)/6
  else if z % 2 = 0 then z/2
  else if (z-m) % 4 = 0 then (z-m)/4 else (z+n)/4

private def Inside (n m : ℕ) (z : ℤ) : Prop := -(m : ℤ) ≤ 3*z ∧ 3*z ≤ n ∧ 3*z+2 ≠ n

private lemma turn_back (eq : n=m+4) (odd : m%2=1)
    (h : P n m (turn n m c)) : P n m c := by
  unfold turn at h
  split_ifs at h
  · obtain ⟨a,b,ha,hb,e⟩ := h
    refine ⟨2*(4*a+1),4*(2*b)+1,(fib_double _).mpr (mulFourAdd ha),
      mulFourAdd ((fib_double _).mpr hb),?_⟩
    have he : 2*(n:ℤ) + c = 8*(((n:ℤ)+1)/6) + m := by omega
    push_cast
    linear_combination 8*e + he
  · have := twice h
    rwa [show 2*(c/2)=c by omega] at this
  · have := rightOne h
    rwa [show 4*((c-m)/4)+m=c by omega] at this
  · have := leftOne h
    rwa [show 4*((c+n)/4)-n=c by omega] at this

private lemma turn_in (eq : n=m+4) (odd : m%2=1)
    (hi : Inside n m c) : Inside n m (turn n m c) := by
  unfold turn Inside at *
  split_ifs <;> omega

private lemma turn_inj (eq : n=m+4) (odd : m%2=1)
    {x y : ℤ} (hx : Inside n m x) (hy : Inside n m y)
    (h : turn n m x = turn n m y) : x = y := by
  unfold Inside at hx hy
  unfold turn at h
  split_ifs at h <;> omega

/-- Failure is invariant under the carry map. Injectivity makes its
restriction to the finite set of failures onto. -/
private lemma turn_fwd (eq : n=m+4) (odd : m%2=1)
    (hi : Inside n m c) (hp : P n m c) : P n m (turn n m c) := by
  let bad := {z : ℤ | Inside n m z ∧ ¬ P n m z}
  have finite : bad.Finite := by
    refine (Set.finite_Icc (-(m : ℤ)) (n : ℤ)).subset ?_
    intro z hz
    have h : Inside n m z := hz.1
    unfold Inside at h
    exact ⟨by omega,by omega⟩
  have maps : Set.MapsTo (turn n m) bad bad := fun _ hz =>
    ⟨turn_in eq odd hz.1,fun h => hz.2 (turn_back eq odd h)⟩
  have inj : Set.InjOn (turn n m) bad :=
    fun _ hx _ hy h => turn_inj eq odd hx.1 hy.1 h
  have onto := ((finite.injOn_iff_bijOn_of_mapsTo maps).mp inj).surjOn
  by_contra badc
  obtain ⟨z,hz,h⟩ := onto (show turn n m c ∈ bad from ⟨turn_in eq odd hi,badc⟩)
  exact hz.2 ((turn_inj eq odd hz.1 hi h).symm ▸ hp)

private lemma decrement (eq : n=m+4) (odd : m%2=1)
    (lo : -(m : ℤ) ≤ 12*c) (hi : 12*c ≤ n) (h : P n m (c+1)) : P n m c := by
  have h₂ := turn_fwd eq odd (by unfold Inside; omega) (bothOne eq h)
  rw [show turn n m (4*c)=2*c by unfold turn; split_ifs <;> omega] at h₂
  have h₁ := turn_fwd eq odd (by unfold Inside; omega) h₂
  rwa [show turn n m (2*c)=c by unfold turn; split_ifs <;> omega] at h₁

private lemma retreat (eq : n=m+4) (odd : m%2=1)
    (h : P n m c) (hi : 12*c ≤ n) (k : ℕ) (lo : -(m : ℤ) ≤ 12*(c-k)) :
    P n m (c-k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply decrement eq odd lo (by omega)
    rw [show c-(k.succ : ℤ)+1=c-(k : ℤ) by omega]
    exact ih (by omega)

private lemma carry_one (eq : n=m+4) (hm : 200 < m) (odd : m%2=1) :
    P n m 1 := by
  have h₀ : P n m 0 := by
    have z : IsFibbinary 0 := by unfold IsFibbinary; decide
    exact ⟨0,0,z,z,by simp⟩
  have h := retreat eq odd h₀ (by omega) (m/16) (by omega)
  have t := rightOne (twice (twice h))
  rw [show 4*(2*(2*(0-((m/16:ℕ):ℤ))))+(m:ℤ)=((m%16:ℕ):ℤ) by omega] at t
  have ht := retreat eq odd t (by omega) (m%16-1) (by omega)
  rwa [show ((m%16:ℕ):ℤ)-((m%16-1:ℕ):ℤ)=1 by omega] at ht

/-- Two sufficiently large odd integers four apart have a common
fibbinary-product neighbour, including the former exceptional residue. -/
theorem shared {n m : ℕ} (eq : n = m + 4) (hm : 200 < m)
    (odd : m % 2 = 1) :
    ∃ v : ℕ, 0 < v ∧ IsFibbinary (m*v) ∧ IsFibbinary (n*v) := by
  obtain ⟨a,b,ha,hb,e⟩ := carry_one eq hm odd
  have rel : n*a+1=m*b := by exact_mod_cast e
  have lt : a < b := by
    by_contra! ge
    have hle := Nat.mul_le_mul (show m ≤ n by omega) ge
    omega
  have l : m*(b-a)=4*a+1 := by
    rw [Nat.mul_sub,← rel,eq,add_mul]
    omega
  have r : n*(b-a)=4*b+1 := by
    rw [eq,add_mul,l,Nat.mul_sub]
    omega
  exact ⟨b-a,by omega,l.symm ▸ mulFourAdd ha,r.symm ▸ mulFourAdd hb⟩


private def small : List ℕ := [
  1,3,1,3,0,0,5,71,1,7,
  13,3,41,11,5,75,1,119,1,15,
  13,3151,53,187,97,1491,45,159,9,4767,
  9,279,1,131,1,495,57,111,57,7,
  1,51,13,3,29,1823,5749,11,2801,343,
  13,51,25,79,313,187,145,147,45,355,
  2237,43,21,1323,1,323,1,19,249,303,
  121,231,1,7,141,451,861,15,53,1675,
  1,227,1,51,1753,15,949,59,1681,1479,
  3645,23843,809,1599,361,27,97,3,3037,47]

set_option maxHeartbeats 800000 in
private lemma table : ∀ i : Fin 100,
    let m := 2*i.val + 1
    let z := small.getD i.val 0
    m ≠ 9 → m ≠ 11 →
    0 < z ∧ (m*z &&& ((m*z) >>> 1)) = 0 ∧
      ((m+4)*z &&& (((m+4)*z) >>> 1)) = 0 := by
  decide +kernel

theorem neighbors (m : ℕ) (ho : Odd m) (h9 : m ≠ 9) (h11 : m ≠ 11) :
    ∃ z : ℕ, 0 < z ∧ IsFibbinary (m*z) ∧ IsFibbinary ((m+4)*z) := by
  have h := Nat.odd_iff.mp ho
  by_cases hb : 200 < m
  · exact shared rfl hb h
  let i : Fin 100 := ⟨m/2, by omega⟩
  have he : 2*i.val+1 = m := by unfold i;dsimp;omega
  have ht := table i
  dsimp only at ht
  rw [he] at ht
  exact ⟨_,ht h9 h11⟩

end Odd266.Four
