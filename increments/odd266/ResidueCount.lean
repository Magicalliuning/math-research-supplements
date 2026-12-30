import Modulus

/-!
# A uniform lower bound for every residue modulo an odd integer

Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
In the full square the successful words in each prescribed residue
already give a fixed fraction of ALL eligible words, depending only
on the modulus. This is not a sampling claim for the greedy orbit.
-/

namespace Odd266.Reflect
open OMA.S_oeis_a266191
open Classical

lemma assemble {x y L : ℕ} (h₁ : x%L = y%L) (h₂ : x/L = y/L) : x=y := by
  calc
    _ = x%L+L*(x/L) := (Nat.mod_add_div _ _).symm
    _ = _ := by rw [h₁,h₂,Nat.mod_add_div]

lemma clipped_count {u : ℕ} (hu : Odd u) (k r : ℕ) :
    let D := radius u k
    ((sample D).filter IsFibbinary).card ≤ (4*stride u)^2 * (residuePass D u r).card := by
  let D := radius u k
  let H := 4 * stride u
  let A := (sample D).filter IsFibbinary
  let G := residuePass D u r
  let high := fun z : ℕ => ((encode D z).1 / 2^k, (encode D z).2 / 2^k)
  let keep := fun z : ℕ => ((encode D z).1 % 2^k, (encode D z).2 % 2^k)
  let read := fun w : ℕ => ((encode D w).1 / stride u, (encode D w).2 / stride u)
  have hkeep (z : ℕ) (hz : z ∈ A) : ∃ w : ℕ, w ∈ G ∧ read w = keep z := by
    obtain ⟨w,hw,hx,hy⟩ := replace hu k r z hz
    exact ⟨w,hw,Prod.ext hx hy⟩
  choose! g hg he using hkeep
  let T := (Finset.range H ×ˢ Finset.range H) ×ˢ G
  have hd : 2*D = H * 2^k := by unfold D H radius;ring
  have hl : 0 < 2^k := by positivity
  have hcard : A.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun z => (high z,g z))
    · intro z hz
      have hp : Eligible D (encode D z) := sample_input (Finset.mem_filter.mp hz).1
      have h1 : (encode D z).1 / 2^k < H := (Nat.div_lt_iff_lt_mul hl).mpr (hd ▸ hp.1)
      have h2 : (encode D z).2 / 2^k < H := (Nat.div_lt_iff_lt_mul hl).mpr (hd ▸ hp.2.1)
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr h1,Finset.mem_range.mpr h2⟩,hg z hz⟩
    · intro x hx y hy hxy
      have eq : g x = g y := congrArg Prod.snd hxy
      have eqh : high x = high y := congrArg Prod.fst hxy
      have eql : keep x = keep y := (he x hx).symm.trans ((congrArg read eq).trans (he y hy))
      have enc : encode D x = encode D y := Prod.ext
        (assemble (L := 2^k) (congrArg Prod.fst eql) (congrArg Prod.fst eqh))
        (assemble (L := 2^k) (congrArg Prod.snd eql) (congrArg Prod.snd eqh))
      simpa only [decode_encode] using congrArg (decode D) enc
  rw [show T.card = H^2 * G.card by
    unfold T; rw [Finset.card_product,Finset.card_product,Finset.card_range,sq]] at hcard
  exact hcard

theorem uniform {u : ℕ} (hu : Odd u) (k r : ℕ) :
    let D := radius u k
    (sample D).card ≤ 2 * (4*stride u)^2 * (residuePass D u r).card := by
  have he : (sample (radius u k)).card ≤
      2 * ((sample (radius u k)).filter IsFibbinary).card := by
    have h := half (width u + k)
    change (Finset.filter _ (Finset.range _)).card ≤ _ at h
    unfold sample
    rw [radius_pow,← pow_succ']
    exact h
  exact he.trans ((Nat.mul_le_mul_left 2 (clipped_count hu k r)).trans_eq (mul_assoc _ _ _).symm)

/-- For the arithmetic sample relevant to an odd target u, z = uP must
be a multiple of u. Even after imposing this condition, a positive
fraction passes, with a bound independent of the shift. -/
theorem multiples {u : ℕ} (hu : Odd u) (k : ℕ) :
    let D := radius u k
    let S := (sample D).filter (fun z => u ∣ z)
    S.card ≤ 2 * (4*stride u)^2 * (S.filter IsFibbinary).card := by
  let D := radius u k
  let S := (sample D).filter (fun z => u ∣ z)
  have hs : S.card ≤ (sample D).card := Finset.card_le_card (Finset.filter_subset _ _)
  have hsub : residuePass D u 0 ⊆ S.filter IsFibbinary := by
    intro z hz
    obtain ⟨hz,hf,h0⟩ := Finset.mem_filter.mp hz
    have hd : u ∣ z := Nat.dvd_of_mod_eq_zero (by simpa using h0)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hz,hd⟩,hf⟩
  exact (hs.trans (uniform hu k 0)).trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))

end Odd266.Reflect
