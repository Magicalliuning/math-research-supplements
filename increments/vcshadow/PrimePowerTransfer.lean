import TransferRigidity
import ResonantBound
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Member sizes congruent to d modulo a prime power

The modulus may be any prime power greater than d. In particular the
characteristic can be smaller than d. Lucas's theorem makes all the
inclusion multiplicities one in the prime field.
-/
namespace VCShadow.FieldProof
open Finset
variable {K : Type*} [Field K] {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} {d p e k : ℕ}

theorem coherent_of_counts (b : ℕ → K) (h0 : ∀ s ≤ d, b s ≠ 0) (hd : b d = 1)
    (hb : ∀ A ∈ F, ∀ s ≤ d, (((A.card-s).choose (d-s)) : K) = b s) :
    Coherent d F (fun S => b S.card) := by
  refine ⟨fun S => h0 S.card,?_⟩
  intro A ha S hsa hs
  have hh : InHull F A := ⟨_,ha,Subset.rfl⟩
  have ht (T : shadow d F) : b T.val.card = 1 :=
    (congrArg b (mem_shadow.mp T.property).1).trans hd
  simp_rw [ht]
  rw [sum_const,nsmul_eq_mul,mul_one,fibre_card hh hsa d hs,hb A ha S.card hs]

theorem choose_prime_power [Fact p.Prime] (hk : k < p^e) (m : ℕ) :
    ((k + p^e*m).choose k : ZMod p) = 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  induction e generalizing k with
  | zero =>
    rw [pow_zero] at hk
    simp [show k = 0 by omega]
  | succ e ih =>
    have hq : k / p < p ^ e := by
      rw [Nat.div_lt_iff_lt_mul hp]
      rwa [pow_succ] at hk
    rw [pow_succ',mul_assoc]
    have h := (ZMod.natCast_eq_natCast_iff _ _ p).mpr
      (Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (p := p) (n := k + p * (p ^ e * m)) (k := k))
    rw [h,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hp,
      Nat.choose_self,one_mul,ih hq]

theorem prime_power_transfer [Fact p.Prime] (hde : d < p^e)
    (hm : ∀ A ∈ F, A.card % (p^e) = d) :
    Transfer d F (shadow d F) (fun _ => (1 : ZMod p)) := by
  refine (coherent_of_counts (K := ZMod p) (F := F) (d := d)
    (fun _ => 1) (fun _ _ => one_ne_zero) rfl ?_).transfer
  intro A ha s hs
  have hh := Nat.mod_add_div A.card (p^e)
  rw [hm A ha] at hh
  have he : A.card - s = d - s + p^e * (A.card / p^e) := by omega
  rw [he,choose_prime_power (show d - s < p^e by omega)]

theorem prime_power_shadow [Fintype α] (hp : p.Prime) (hd : 1 ≤ d) (hde : d < p^e)
    (hne : F.Nonempty) (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F)
    (hm : ∀ A ∈ F, A.card % (p^e) = d) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  let _ : Fact p.Prime := ⟨hp⟩
  exact (prime_power_transfer hde hm).coherent.classify hd hne hac hv hl

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.prime_power_transfer
#print axioms VCShadow.FieldProof.prime_power_shadow
