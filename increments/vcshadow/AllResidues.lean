import PrimePowerTransfer
import TradeRigidity

/-!
# Both conclusions for all common residues modulo primes greater than d
-/
namespace VCShadow.FieldProof
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]
    {F : Finset (Finset α)} {d p r : ℕ}

theorem all_residues_shadow (hp : p.Prime) (hd : 1 ≤ d) (hdp : d < p)
    (hne : F.Nonempty) (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F)
    (hm : ∀ A ∈ F, A.card % p = r) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  by_cases he : r = d
  · subst r
    exact prime_power_shadow (e := 1) hp hd (by simpa using hdp) hne hac hv hl
      (by simpa using hm)
  exact congruent_shadow hp hd hdp hne hac hv hl hm he

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.all_residues_shadow
