import SplitMap

/-!
# Every common residue modulo a prime greater than d

The only assumptions on the occupied ranks beyond the original
minimum size are congruence and p > d. The number of ranks is arbitrary.
-/
namespace VCShadow.FieldProof
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {d r p : ℕ}

omit [DecidableEq α] in
theorem low_residue_size (hdp : d < p) (hl : Large d F)
    (hr : r ≤ d) (hm : ∀ A ∈ F, A.card % p = r) :
    ∀ A ∈ F, d + r + 1 ≤ A.card := by
  intro A ha
  have hc := hl A ha
  have he := hm A ha
  have hh : p ≤ A.card := by
    by_contra! hlt
    rw [Nat.mod_eq_of_lt hlt] at he
    omega
  have hs := Nat.mod_add_div A.card p
  have ho : 1 ≤ A.card / p := Nat.div_pos hh (by omega)
  have hb := Nat.mul_le_mul_left p ho
  rw [Nat.mul_one] at hb
  omega

theorem congruent_bound [Fintype α] (hp : p.Prime) (hdp : d < p)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F)
    (hm : ∀ A ∈ F, A.card % p = r) :
    F.card ≤ (shadow d F).card := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨X,hx⟩
  · simp
  have hrp : r < p := (hm X hx) ▸ Nat.mod_lt _ hp.pos
  rcases lt_or_ge r d with hr | hr
  · let _ : Fact p.Prime := ⟨hp⟩
    have h := (level_iff hrp).mpr hm
    exact h.bound (prime_scalars hdp) hr
      (fun A ha => Nat.le_of_succ_le (low_residue_size hdp hl hr.le hm A ha)) hac hv
  exact zero_or_high_bound hp hdp hac hv hl hrp (Or.inr hr) hm

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.congruent_bound
