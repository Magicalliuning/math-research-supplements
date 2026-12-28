import BabaiSeressMarkedObservations
import BabaiSeressExactMarker
import Mathlib.Data.ZMod.Basic

/-! # Short conjugators reproduce local support counts modulo a prime -/

namespace BabaiSeressConjugacyProfiles

open Finset Equiv Equiv.Perm Function BabaiSeressDiameterTransfer BabaiSeressMarkedObservations
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]
abbrev Alt (X : Type*) [Fintype X] [DecidableEq X] := alternatingGroup X

def errorWord (d e h : Alt X) := e⁻¹*(h*d*h⁻¹)
def profile (d e h : Alt X) (U : Finset X) := (U ∩ (errorWord d e h).val.support).card

private theorem scan {K : Type*} [Field K] (d e h : Alt X) (U : Finset X) :
    (profile d e h U : K)=∑ x, if h.val x∈U ∧ h.val (d.val x)≠e.val (h.val x) then 1 else 0 := by
  classical
  let f (y : X) : K := if y∈U ∧ (errorWord d e h).val y≠y then 1 else 0
  have same (x : X) : (errorWord d e h).val (h.val x)=h.val x ↔ h.val (d.val x)=e.val (h.val x) := by
    change e.val.symm (h.val (d.val (h.val.symm (h.val x))))=h.val x ↔ _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_eq]
  have setEq : U ∩ (errorWord d e h).val.support=univ.filter (fun x => x∈U ∧ (errorWord d e h).val x≠x) := by
    ext x; simp
  calc
    _ = ∑ y, f y := by simp only [profile,setEq,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,f]
    _ = ∑ x, f (h.val x) := (Equiv.sum_comp h.val f).symm
    _ = _ := by
      apply sum_congr rfl; intro x _
      exact if_congr (and_congr_right (fun _ => not_congr (same x))) rfl rfl

/-- One short conjugator matches all prescribed regional counts modulo `p`.
The comparison conjugator `u` has unrestricted length. -/
theorem short_profiles {S : Set (Alt X)} (gen : Subgroup.closure S=⊤) [Nonempty X]
    (p : ℕ) [Fact p.Prime] (k : ℕ) (regions : Fin k → Finset X) (d e u : Alt X) :
    ∃ h, Short S (Fintype.card X^(3*(k*(p-1)))) h ∧
      ∀ i, profile d e h (regions i) ≡ profile d e u (regions i) [MOD p] := by
  classical
  let B := (univ : Finset (ZMod p)).erase 0
  let J := Fin k × ↥B
  let enum := (Fintype.equivFin J).symm
  let y₀ := Classical.choice (inferInstance : Nonempty X)
  let start (_ : Fin (Fintype.card J)) (x : X) := (x,d.val x)
  let target (i : Fin k) : ZMod p := profile d e u (regions i)
  let avoid (j : Fin (Fintype.card J)) := target (enum j).1+(enum j).2.val
  let F (j : Fin (Fintype.card J)) (x : X) (y : X × X) : ZMod p :=
    (if y.1∈regions (enum j).1 ∧ y.2≠e.val y.1 then 1 else 0) -
    (if x=y₀ then avoid j else 0)
  have value (h : Alt X) (j : Fin (Fintype.card J)) : (∑ x, F j x (h • start j x))=
      (profile d e h (regions (enum j).1) : ZMod p)-avoid j := by
    rw [scan]
    change (∑ x, ((if h.val x∈_ ∧ h.val (d.val x)≠e.val (h.val x) then 1 else 0)-
      (if x=y₀ then avoid j else 0)))=_
    rw [sum_sub_distrib]
    simp
  have good (j) : (∑ x, F j x (u • start j x))≠0 := by
    rw [value]
    apply sub_ne_zero.mpr
    change target (enum j).1≠target (enum j).1+(enum j).2.val
    have ne := (mem_erase.mp (enum j).2.2).1
    simpa using ne
  obtain ⟨h,hc,excluded⟩ := short_factors gen start F good
  have dim : Fintype.card J=k*(p-1) := by
    simp [J,B,ZMod.card]
  refine ⟨h,?_,fun i => (ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  · apply short_mono _ hc
    rw [dim,Fintype.card_prod,pow_mul (Fintype.card X) 3]
    apply Nat.pow_le_pow_left
    exact (by ring : Fintype.card X*(Fintype.card X*Fintype.card X)=Fintype.card X^3).le
  · by_contra ne
    let a : ZMod p := (profile d e h (regions i) : ZMod p)-target i
    have an : a≠0 := sub_ne_zero.mpr ne
    let s : J := (i,⟨a,mem_erase.mpr ⟨an,mem_univ _⟩⟩)
    have no := excluded (enum.symm s)
    rw [value] at no
    apply no
    simp only [avoid,Equiv.apply_symm_apply,s,a]
    ring

/-- A single short odd word works for all subsequent choices of regions
and primes. With a long conjugator its error is exactly the marked triple. -/
theorem three_marks_modulo {S : Set (Alt X)} (gen : Subgroup.closure S=⊤)
    (v : Fin 5 ↪ X) (room : 7≤Fintype.card X) :
    ∃ d : Alt X, Short S (Fintype.card X^6) d ∧ Odd (orderOf d) ∧
      ∀ (p : ℕ) [Fact p.Prime] (k : ℕ) (regions : Fin k → Finset X),
      ∃ h, Short S (Fintype.card X^(3*(k*(p-1)))) h ∧ ∀ i,
        profile d (d^4) h (regions i) ≡ ((regions i) ∩ {v 0,v 1,v 2}).card [MOD p] := by
  let : Nonempty X := ⟨v 0⟩
  obtain ⟨d,u,dc,odd,exactSupport⟩ := BabaiSeressExactMarker.exact_three_point_error gen v room
  refine ⟨d,dc,odd,fun p _ k regions => ?_⟩
  obtain ⟨h,hc,matchCount⟩ := short_profiles gen p k regions d (d^4) u
  refine ⟨h,hc,fun i => ?_⟩
  have eq : profile d (d^4) u (regions i)=((regions i) ∩ {v 0,v 1,v 2}).card :=
    congrArg (fun T : Finset X => (regions i ∩ T).card) exactSupport
  rw [←eq]
  exact matchCount i

end BabaiSeressConjugacyProfiles

#print axioms BabaiSeressConjugacyProfiles.short_profiles
#print axioms BabaiSeressConjugacyProfiles.three_marks_modulo
