import Compress
import Count

/-!
# The fixed-width comparison on all eligible odd pair products
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
Sources: OEIS A266191, A003714, and the shifted-window reduction
https://github.com/lefttosolve2/open-math-agents/pull/400585 .

This is an arithmetic analogue. We distinguish the full pool of
eligible odd products from the products sampled by the greedy rule.
-/

namespace Odd266.Reflect
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R2
open Classical

def cutoff (u r : ℕ) := width u + ((r+1)+3) + 2
def lossFactor (u r : ℕ) := 4 * (tags u r).card

noncomputable def pool (u r n : ℕ) : Finset ℕ :=
  let B := 2^(n+1)
  let A := mult r * B^2
  (Finset.range (A+1)).filter (fun p =>
    Odd p ∧ u*p ≤ A ∧ IsFibbinary ((B+1)*(u*p)))

noncomputable def passed (u r n : ℕ) : Finset ℕ :=
  (pool u r n).filter (fun p => middle r n (u*p))

lemma pool_mem {u p : ℕ} (hu : Odd u) (n r : ℕ) (hp : Odd p)
    (hb : u*p ≤ mult r * (2^(n+1))^2) (hf : IsFibbinary ((2^(n+1)+1)*(u*p))) :
    p ∈ pool u r n := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left _ hu.pos).trans hb)),hp,hb,hf⟩

theorem arithmetic_comparison {u : ℕ} (hu : Odd u) (r n : ℕ) (hn : cutoff u r ≤ n) :
    (pool u r n).card ≤ lossFactor u r * (passed u r n).card := by
  let k := n - cutoff u r
  let D := size u r k
  let B := 2^(n+1)
  have he : B = 2*D := by
    unfold B D
    rw [special_width]
    unfold k cutoff at *
    congr 1
    omega
  have h₁ : (pool u r n).card ≤ (wideSet u r k).card := by
    apply Finset.card_le_card_of_injOn (fun p => u*p)
    · intro p hp
      obtain ⟨_,_,hb,hf⟩ := Finset.mem_filter.mp hp
      unfold wideSet
      rw [← he]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hb),hf⟩
    · exact fun _ _ _ _ h => Nat.mul_left_cancel hu.pos h
  have hsub : residuePass D u 0 ⊆ (passed u r n).image (u * ·) := by
    intro z hz
    obtain ⟨hz,hfz,hzero⟩ := Finset.mem_filter.mp hz
    obtain ⟨hb,ho,hf⟩ := Finset.mem_filter.mp hz
    have hl : z < (2*D)^2 := Finset.mem_range.mp hb
    obtain ⟨p,rfl⟩ := Nat.dvd_of_mod_eq_zero (by simpa using hzero : z%u=0)
    have hp := (Nat.odd_mul.mp ho).2
    have hs : u*p ≤ mult r * B^2 := by
      rw [he]
      exact hl.le.trans (Nat.le_mul_of_pos_left _ (by unfold mult;positivity))
    rw [← he] at hf
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr
      ⟨pool_mem hu n r hp hs hf,(window (n := n) (r := r) hs hf).mp hfz⟩,rfl⟩
  exact (h₁.trans (wide_count hu r k 0)).trans
    (Nat.mul_le_mul_left _ ((Finset.card_le_card hsub).trans Finset.card_image_le))

/-- Actual samples lie in the arithmetic pool. No assertion is made
that all pool elements appear. -/
theorem actual_input {n u r m : ℕ} (hu : Odd u) (hv : Ray (m+4) (proxy n u))
    (hs : u * pair m ≤ mult r * (2^(n+1))^2) : pair m ∈ pool u r n := by
  have hp : Odd (pair m) := Odd266.Count.core_odd
    (Nat.mul_pos (a_pos (by omega)) (a_pos (by omega)))
  have hf := (strip_pair m _).mp (winner_test hv)
  rw [proxy,mul_assoc] at hf
  exact pool_mem hu n r hp hs hf

/-- An omission forces all actual shifted winners at sufficiently large
scales to avoid the passing subpool, whatever the size parameter r. -/
theorem avoids_passed {u j : ℕ} (hu : Odd u)
    (hmiss : ¬ ∃ i : ℕ, 1 ≤ i ∧ a i = 2^j*u)
    {n m : ℕ} (hn : j ≤ n+1) (hv : Ray (m+4) (proxy n u)) (r : ℕ) :
    pair m ∉ passed u r n := by
  intro h
  obtain ⟨h,hf⟩ := Finset.mem_filter.mp h
  obtain ⟨_,_,hs,_⟩ := Finset.mem_filter.mp h
  obtain ⟨e,he⟩ := hv
  have hm := window_prefix (r := r) hu.pos he hs hf j (by omega)
  obtain ⟨i,hi,_,hi'⟩ := mem_terms_iff_exists_a.mp hm
  exact hmiss ⟨i,hi,hi'⟩

end Odd266.Reflect
