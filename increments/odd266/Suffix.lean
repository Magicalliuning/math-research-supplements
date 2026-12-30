import Half

/-!
# Short odd fibbinary suffixes in every residue class
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
Uses the elementary base-four subset-sum theorem from #344571,
https://github.com/lefttosolve2/open-math-agents .
-/

namespace Odd266.Reflect
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R2

def width (u : ℕ) :=
  let L := Nat.log 4 u + 2
  2 * (L * (70 * (Nat.log 2 L + 1) + 420)) + 2

lemma short_sum (m : ℕ) : ∑ j ∈ Finset.range m, 4^j < 4^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,pow_succ]
    omega

/-- The extra high zero at bit width u can separate the suffix
from any higher fibbinary block. -/
lemma suffix (u : ℕ) (hu : Odd u) (c r : ℕ) :
    ∃ p : ℕ, p < 2^(width u) ∧ Odd p ∧ IsFibbinary p ∧ (p+c)%u = r%u := by
  by_cases he : u=1
  · subst u
    exact ⟨1,Nat.one_lt_pow (show width 1 ≠ 0 by dsimp only [width];omega) (by decide),by decide,
      one_fib,by simp only [Nat.mod_one]⟩
  have hu3 : 3 ≤ u := by have := Nat.odd_iff.mp hu; omega
  have hcop : Nat.Coprime 4 u := (Nat.coprime_two_left.mpr hu).pow_left 2
  obtain ⟨w,_,hw⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (by omega)
  let x := r + u - ((1+c)%u)
  have hmod : (x + (1+c))%u = r%u := by
    have hlt := Nat.mod_lt (1+c) hu.pos
    rw [← Nat.add_mod_mod,show x + (1+c)%u = r+u by unfold x;omega,Nat.add_mod_right]
  let m := (Nat.log 4 u + 2) * (70 * (Nat.log 2 (Nat.log 4 u + 2) + 1) + 420)
  obtain ⟨s,hs,hr⟩ := base_four_subset_sum hu hu3 (w*x)
  let z := ∑ j ∈ s, 4^j
  have hz : z < 4^m :=
    (Finset.sum_le_sum_of_subset (Finset.mem_powerset.mp hs)).trans_lt (short_sum m)
  have hfour : 4*z ≡ x [MOD u] := by
    have h1 : 4*w ≡ 1 [MOD u] := by
      change (4*w)%u = 1%u
      rwa [Nat.mod_eq_of_lt (show 1 < u by omega)]
    have h2 : 4*z ≡ 4*(w*x) [MOD u] := Nat.ModEq.mul_left 4 hr
    rw [← mul_assoc] at h2
    simpa only [one_mul] using h2.trans (h1.mul_right x)
  refine ⟨1 + 4*z,?_,Nat.odd_iff.mpr (by omega),?_,?_⟩
  · change 1 + 4*z < 2^(2*m+2)
    rw [pow_add,pow_mul]
    change 1 + 4*z < 4^m*4
    omega
  · exact (blocks (n := 1) z (b := 1) (by decide)).mpr
      ⟨one_fib,subset_sum_four_fibbinary s,.inl (by decide)⟩
  · rw [show 1+4*z+c = 4*z+(1+c) by omega]
    exact (show (4*z+(1+c))%u = (x+(1+c))%u from hfour.add_right _).trans hmod

/-- Truncating two summands preserves simultaneous validity of their
sum, including when their low blocks overflow. -/
lemma truncate_add {a b : ℕ} (k : ℕ) (ha : IsFibbinary a)
    (hb : IsFibbinary b) (hf : IsFibbinary (a+b)) :
    IsFibbinary (a % 2^k + b % 2^k) := by
  cases k with
  | zero => rw [pow_zero,Nat.mod_one,Nat.mod_one]; unfold IsFibbinary;decide
  | succ k =>
    let L := 2^(k+1)
    let x := a%L
    let y := b%L
    have hl : 0 < L := by unfold L; positivity
    have hx : 3*x < 2*L := leading (k+1) _ (Nat.mod_lt _ hl) (truncate _ _ ha)
    have hy : 3*y < 2*L := leading (k+1) _ (Nat.mod_lt _ hl) (truncate _ _ hb)
    have hmod : IsFibbinary ((x+y)%L) := by
      have h := truncate _ (k+1) hf
      rwa [Nat.add_mod] at h
    change IsFibbinary (x+y)
    by_cases h : x+y < L
    · rwa [Nat.mod_eq_of_lt h] at hmod
    have hL : L = 2^k*2 := pow_succ _ _
    have hr : x+y-L < 2^k := by omega
    rw [Nat.mod_eq_sub_mod (by omega : L ≤ x+y),Nat.mod_eq_of_lt (by omega)] at hmod
    have ht := (blocks (n := k) 1 (b := x+y-L) (by omega)).mpr
      ⟨hmod,one_fib,Or.inl hr⟩
    change IsFibbinary (x+y-L + L*1) at ht
    rwa [mul_one,Nat.sub_add_cancel (by omega)] at ht

end Odd266.Reflect
