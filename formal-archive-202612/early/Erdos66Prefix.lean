import FormalConjecturesForMathlib.Combinatorics.Additive.Convolution
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
A necessary condition for a witness to Erdős problem 66. The last theorem
bounds how soon all members of a prefix can reappear at a common shift.
-/

open Filter AdditiveCombinatorics
open scoped Topology

namespace Erdos66Prefix

/-- A shift copies a prefix when every member of the prefix has its translate in the set. -/
def CopiesPrefix (A : Set ℕ) (n h : ℕ) : Prop :=
  ∀ x ∈ A, x ≤ n → x + h ∈ A

open scoped Classical in
/-- Count only representations whose second summand survives translation. Swapping
coordinates in the second image accounts for both orders even with missing translates. -/
theorem translated_pairs_le {A : Set ℕ} {n h : ℕ} (sep : n < h) :
    2 * ((Finset.antidiagonal n).filter
      (fun p : ℕ × ℕ ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.2 + h ∈ A)).card ≤ sumRep A (n + h) := by
  classical
  let pairs (m : ℕ) := (Finset.antidiagonal m).filter (fun p : ℕ × ℕ ↦ p.1 ∈ A ∧ p.2 ∈ A)
  have mem {x y m : ℕ} : (x, y) ∈ pairs m ↔ x + y = m ∧ x ∈ A ∧ y ∈ A := by
    simp [pairs, Finset.mem_antidiagonal]
  let kept := (Finset.antidiagonal n).filter (fun p : ℕ × ℕ ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.2 + h ∈ A)
  have kept_mem {x y : ℕ} : (x, y) ∈ kept ↔ x + y = n ∧ x ∈ A ∧ y ∈ A ∧ y + h ∈ A := by
    simp [kept, Finset.mem_antidiagonal]
  let left : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.2 + h, p.1)
  let right : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1, p.2 + h)
  have hleft : Function.Injective left := by
    rintro ⟨x, y⟩ ⟨u, v⟩ he
    have coords := Prod.ext_iff.mp he
    exact Prod.ext coords.2 (Nat.add_right_cancel coords.1)
  have hright : Function.Injective right := by
    rintro ⟨x, y⟩ ⟨u, v⟩ he
    simpa [right] using he
  have hd : Disjoint (kept.image left) (kept.image right) := by
    rw [Finset.disjoint_left]
    rintro z hz hz'
    obtain ⟨⟨x, y⟩, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨⟨u, v⟩, huv, he⟩ := Finset.mem_image.mp hz'
    have eq : u = y + h := congrArg Prod.fst he
    have hu := (kept_mem.mp huv).1
    omega
  have sub : kept.image left ∪ kept.image right ⊆ pairs (n + h) := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hs, hx, _, hshift⟩ := kept_mem.mp hxy
      exact mem.mpr ⟨by omega, hshift, hx⟩
    · obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hs, hx, _, hshift⟩ := kept_mem.mp hxy
      exact mem.mpr ⟨by omega, hx, hshift⟩
  have hc := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ hleft,
    Finset.card_image_of_injective _ hright, ← two_mul] at hc
  simpa only [sumRep_def, pairs, kept] using hc

/-- An exact prefix copy preserves every second summand. -/
theorem double_sumRep_le {A : Set ℕ} {n h : ℕ} (sep : n < h)
    (copy : CopiesPrefix A n h) : 2 * sumRep A n ≤ sumRep A (n + h) := by
  classical
  apply le_trans _ (translated_pairs_le (A := A) sep)
  apply Nat.mul_le_mul_left
  rw [sumRep_def]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hmem, ha, hb⟩ := Finset.mem_filter.mp hp
  have hs := Finset.mem_antidiagonal.mp hmem
  exact Finset.mem_filter.mpr ⟨hmem, ha, hb, copy _ hb (by omega)⟩

/-- Every sufficiently long copied prefix has a translated target of at least
polynomial exponent `q`, for any fixed `q < 2`. -/
theorem copied_prefix_log_bound {A : Set ℕ} {c q : ℝ} (hc₀ : c ≠ 0)
    (hlim : Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c))
    (hq : 0 < q) (hlt : q < 2) :
    ∀ᶠ n : ℕ in atTop, ∀ h, n < h → CopiesPrefix A n h →
      q * Real.log n ≤ Real.log (n + h : ℕ) := by
  have hc : 0 < c := lt_of_le_of_ne (ge_of_tendsto hlim (Eventually.of_forall fun n ↦
    div_nonneg (Nat.cast_nonneg (sumRep A n)) (Real.log_natCast_nonneg n))) (Ne.symm hc₀)
  let e := c * (2 - q) / (2 + q)
  have hden : 0 < 2 + q := by linarith
  have he : 0 < e := div_pos (mul_pos hc (sub_pos.mpr hlt)) hden
  have heq : (c + e) * q = 2 * (c - e) := by
    dsimp [e]
    field_simp
    ring
  have hb := hlim.eventually (Ioo_mem_nhds (show c - e < c by linarith)
    (show c < c + e by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hb
  filter_upwards [eventually_ge_atTop (max N 2)] with n hn
  intro h hsep hcopy
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have ht' : 1 < ((n + h : ℕ) : ℝ) := by exact_mod_cast (show 1 < n + h by omega)
  have low := (lt_div_iff₀ (Real.log_pos hn')).mp (hN n (by omega)).1
  have high := (div_lt_iff₀ (Real.log_pos ht')).mp (hN (n+h) (by omega)).2
  have count : 2 * (sumRep A n : ℝ) ≤ (sumRep A (n+h) : ℝ) := by
    exact_mod_cast double_sumRep_le hsep hcopy
  apply (mul_le_mul_iff_right₀ (show 0 < c + e by linarith)).mp
  calc
    (c + e) * (q * Real.log n) = 2 * ((c - e) * Real.log n) := by rw [← mul_assoc, heq]; ring
    _ ≤ 2 * (sumRep A n : ℝ) := by linarith
    _ ≤ (sumRep A (n+h) : ℝ) := count
    _ ≤ (c + e) * Real.log (n + h : ℕ) := high.le

end Erdos66Prefix
