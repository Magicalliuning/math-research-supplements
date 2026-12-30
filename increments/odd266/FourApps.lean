import Four
import Propagation

/-!
# Exact arithmetic classification and consequences for A266191
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).

The ratio-gap obstruction is the one from @er3s56's A269363 R2,
PR #163224. The positive direction, including n = 5 modulo 6,
is proved in Four.lean.
-/

namespace Odd266.Four
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R2 Odd266.State Odd266.Graph Odd266.Count

theorem classification {m : ℕ} (ho : Odd m) :
    Joint m (m+4) ↔ m ≠ 9 ∧ m ≠ 11 := by
  constructor
  · rintro ⟨t,ht,ha,hb⟩
    have h1 := (fib_equiv _).mpr ha
    have h2 := (fib_equiv _).mpr hb
    have h := OMA.R_oeis_a269363_R2.no_common_of_ratio_gap ho.pos ht 0 (v := m+4)
    constructor <;> intro he <;> subst m <;> exact h (by decide) (by decide) ⟨h1,h2⟩
  · exact fun h => neighbors _ ho h.1 h.2

/-- The second core, the occurrence level and the rest of the inventory
may be arbitrary. Use the exact odd part of the older entry. -/
theorem forward_option (m : ℕ) :
    let x := core (a (m+2))
    Door (terms m) (x+4) ↔ x ≠ 9 ∧ x ≠ 11 := by
  dsimp only
  rw [door_iff (actual_ready m)]
  unfold lastPair
  rw [terms_dropLast_getLastD]
  exact classification (core_odd (a_pos (by omega)))

lemma link_13 : Joint 1 13 :=
  ⟨5,by decide,by unfold IsFibbinary;decide,by unfold IsFibbinary;decide⟩

lemma link_15 : Joint 3 15 :=
  ⟨11,by decide,by unfold IsFibbinary;decide,by unfold IsFibbinary;decide⟩

/-- Every odd target greater than 3 has a strictly smaller predecessor
which shares a positive multiplier. The predecessor is m-4, with two
explicit replacements. -/
theorem predecessor {y : ℕ} (hy : Odd y) (hl : 3 < y) :
    ∃ x, Odd x ∧ x < y ∧ Joint x y ∧
      (x+4 = y ∨ (x = 1 ∧ y = 13) ∨ (x = 3 ∧ y = 15)) := by
  by_cases h13 : y = 13
  · subst y; exact ⟨1,by decide,by decide,link_13,by omega⟩
  by_cases h15 : y = 15
  · subst y; exact ⟨3,by decide,by decide,link_15,by omega⟩
  have h := Nat.odd_iff.mp hy
  have ho : Odd (y-4) := Nat.odd_iff.mpr (by omega)
  refine ⟨y-4,ho,by omega,?_,by omega⟩
  have hp := (classification ho).mpr ⟨by omega,by omega⟩
  rwa [Nat.sub_add_cancel (by omega : 4 ≤ y)] at hp

/-- If the two seeds recur but some dyadic level is missing, take the
first nonrecurrent odd core. Its fixed smaller predecessor recurs and
offers a one-step route every time. Beyond a single cutoff every legal
intermediate value on any such route loses to a strictly cheaper value. -/
theorem first_obstruction (ha : Late 1) (hb : Late 3) (hno : ¬ Permutation) :
    ∃ x y : ℕ, Odd x ∧ Odd y ∧ x < y ∧
      (x+4 = y ∨ (x = 1 ∧ y = 13) ∨ (x = 3 ∧ y = 15)) ∧
      (∀ z, Odd z → z < y → Late z) ∧ ¬ Late y ∧
      (∀ B, ∃ m ≥ B, core (a (m+2)) = x ∧ Door (terms m) y) ∧
      ∃ N, ∀ m ≥ N, ∀ w, Legal (terms m) w →
        Clear (terms m ++ [w]) y → a (m+4) < w := by
  classical
  have h : ∃ y : ℕ, Odd y ∧ ¬ Late y := by
    by_contra! h
    exact hno (all_late.mpr h)
  let y := Nat.find h
  obtain ⟨hy,hn⟩ : Odd y ∧ ¬ Late y := Nat.find_spec h
  have hmin (z : ℕ) (hz : Odd z) (hl : z < y) : Late z := by
    by_contra hno'
    exact (Nat.find_min h hl) ⟨hz,hno'⟩
  have h1 : y ≠ 1 := fun e => hn (e.symm ▸ ha)
  have h3 : y ≠ 3 := fun e => hn (e.symm ▸ hb)
  have hodd := Nat.odd_iff.mp hy
  obtain ⟨x,hx,hxy,hjoint,hlink⟩ := predecessor hy (by omega)
  refine ⟨x,y,hx,hy,hxy,hlink,hmin,hn,?_,bypass hn⟩
  intro B
  obtain ⟨i,hi,⟨e,he⟩⟩ := returns_of_late hx (hmin x hx hxy) (B+2)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
  have hc : core (a (m+2)) = x := by
    have h' := oddPart_pow_two_mul e x
    rw [oddPart_of_odd hx,← he,core_spec (a (m+2)),oddPart_pow_two_mul,
      oddPart_of_odd (core_odd (a_pos (by omega)))] at h'
    exact h'
  refine ⟨m,by omega,hc,(door_iff (actual_ready m) _).mpr ?_⟩
  unfold lastPair
  rw [terms_dropLast_getLastD]
  change Joint (core (a (m+2))) y
  rwa [hc]

end Odd266.Four
