import Suffix

/-!
# Passing inputs in each fixed odd residue class
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
The bit-pattern test is for OEIS A003714, as it occurs in A266191.
The map in this file keeps a prescribed low part of two blocks as
recoverable information. The discarded high parts have bounded size.
-/

namespace Odd266.Reflect
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R2
open Classical

lemma pass_blocks {k D : ℕ} (hd : D = 2^k) {p : ℕ × ℕ} (h : Pass D p) :
    IsFibbinary p.1 ∧ IsFibbinary p.2 ∧ IsFibbinary (p.2+p.1) := by
  rcases p with ⟨a,b⟩
  change (a < 2*D ∧ b < 2*D ∧ Odd b ∧ IsFibbinary ((2*D+1)*(b+2*D*a))) ∧
    IsFibbinary (b+2*D*a) at h
  obtain ⟨⟨ha,hb,ho,hf⟩,hg⟩ := h
  have hB : 2*D = 2^(k+1) := by rw [hd,pow_succ']
  rw [hB] at ha hb hf hg
  have hr := (carry_free hb ho ha hf).mp hg
  exact ⟨((blocks _ hb).mp hg).2.1,((blocks _ hb).mp hg).1,
    ((blocks _ hr).mp (unpack hb hf).2.1).1⟩

def stride (u : ℕ) := 2^(width u + 1)
def radius (u k : ℕ) := 2 * stride u * 2^k

lemma radius_pow (u k : ℕ) : radius u k = 2^(width u+k+2) := by
  rw [radius,stride,← pow_succ', ← pow_add]
  congr 1
  omega

/-- Fit a pair of small, additively compatible words into the large
square and prescribe the final residue of their concatenation. -/
theorem insert {u : ℕ} (hu : Odd u) (k r : ℕ) {x y : ℕ}
    (fx : IsFibbinary x) (fy : IsFibbinary y) (fs : IsFibbinary (y+x))
    (hs : y+x < 2 * 2^k) :
    ∃ q : ℕ × ℕ, Pass (radius u k) q ∧ decode (radius u k) q % u = r % u ∧
      q.1 / stride u = x ∧ q.2 / stride u = y := by
  let H := stride u
  let D := radius u k
  have hH : 0 < H := by unfold H stride;positivity
  obtain ⟨b,hb,ho,hf,he⟩ := suffix u hu (H*y + 2*D*(H*x)) r
  have hc : b < H := hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hsmall : b+H*(y+x) < D := by
    have h := Nat.mul_le_mul_left H (show y+x+1 ≤ 2 * 2^k from hs)
    rw [mul_add, mul_one, ← mul_assoc H 2, mul_comm H 2] at h
    change b+H*(y+x) < 2*H*2^k
    omega
  have hb' : b+H*y < D := by rw [mul_add] at hsmall;omega
  have hodd : Odd (b+H*y) := by
    unfold H stride
    rw [pow_succ',mul_assoc]
    exact Nat.odd_iff.mpr (by have := Nat.odd_iff.mp ho;omega)
  refine ⟨(H*x,b+H*y),?_,?_,Nat.mul_div_cancel_left _ hH,?_⟩
  · apply build_pass (radius_pow u k) hb' hodd
    · exact (blocks _ hc).mpr ⟨hf,fy,.inl hb⟩
    · exact fibbinary_pow_two_mul _ _ fx
    · rw [add_assoc, ← mul_add]
      exact hsmall.trans_le (Nat.le_mul_of_pos_left _ (by decide))
    · rw [add_assoc, ← mul_add]
      exact (blocks _ hc).mpr ⟨hf,fs,.inl hb⟩
    · left
      rw [add_assoc, ← mul_add]
      exact hsmall
  · change (b+H*y+2*D*(H*x))%u = r%u
    rwa [add_assoc]
  · change (b+H*y)/H=y
    rw [Nat.add_mul_div_left _ _ hH,Nat.div_eq_of_lt hc,zero_add]

noncomputable def residuePass (D u r : ℕ) :=
  (sample D).filter (fun z => IsFibbinary z ∧ z%u = r%u)

/-- Recovering the two low parts of a passing input. -/
lemma replace {u : ℕ} (hu : Odd u) (k r : ℕ) (z : ℕ)
    (hz : z ∈ (sample (radius u k)).filter IsFibbinary) :
    let D := radius u k
    ∃ w ∈ residuePass D u r,
      (encode D w).1 / stride u = (encode D z).1 % 2^k ∧
      (encode D w).2 / stride u = (encode D z).2 % 2^k := by
  let D := radius u k
  let p := encode D z
  obtain ⟨hz,hf⟩ := Finset.mem_filter.mp hz
  have hp : Pass D p := by
    refine ⟨sample_input hz,?_⟩
    change IsFibbinary (decode D (encode D z))
    rwa [decode_encode]
  obtain ⟨fa,fb,fr⟩ := pass_blocks (radius_pow u k) hp
  have hl : p.2 % 2^k + p.1 % 2^k < 2 * 2^k := by
    have hL : 0 < 2^k := by positivity
    have := Nat.mod_lt p.1 hL
    have := Nat.mod_lt p.2 hL
    omega
  obtain ⟨q,⟨hq,hpass⟩,he,hx,hy⟩ := insert hu k r (truncate _ _ fa)
    (truncate _ _ fb) (truncate_add k fb fa fr) hl
  refine ⟨decode D q,Finset.mem_filter.mpr ⟨sample_output hq,hpass,he⟩,?_⟩
  rw [encode_decode hq.2.1]
  exact ⟨hx,hy⟩

end Odd266.Reflect
