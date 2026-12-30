import ConeParent
/-!
# Exact R8.H1 in the public A303462 model

Liuning Peng (@Magicalliuning), with Gemini 4 Neon and OpenAI Codex.
Reuses the public greedy prefix criterion from PrefixCone.lean.
The original occurrence and self-similarity arguments draw on @Ho2ru's
A303462 notes. The reduction R8 is a supplement only.
-/
namespace Cone22
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure Suffix303
private lemma digitStr_eq_tape_terms (k : ℕ) :
    digitStr (fun i => a (i + 1)) k = tape (terms k) := by
  rw [str_eq]
  congr 1
  have hlen : (terms k).length = k := terms_length k
  conv_lhs => rw [← hlen]
  apply fixed_seg
  intro i hi
  have hi' : i < k := by omega
  have eq := terms_getD_eq_a (n := i + 1) (N := k) (by omega) hi'
  rw [Nat.add_sub_cancel] at eq
  exact eq.symm

private lemma benford_cone_prefix : ∀ r q x : ℕ, 1 ≤ q →
    q * 10 ^ r ≤ x → x < (q + 1) * 10 ^ r → word q <+: word x
  | 0, q, x, _, hlo, hhi => by
    simp only [pow_zero, mul_one] at hlo hhi
    have : x = q := by omega
    subst this; exact List.prefix_rfl
  | r + 1, q, x, hq, hlo, hhi => by
    have hlo' : q * 10 ^ r ≤ x / 10 := by
      rw [pow_succ, ← mul_assoc] at hlo
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr hlo
    have hhi' : x / 10 < (q + 1) * 10 ^ r := by
      rw [pow_succ, ← mul_assoc] at hhi
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr hhi
    have hih := benford_cone_prefix r q (x / 10) hq hlo' hhi'
    have hx_pos : 0 < x := by
      have h1 : 0 < 10 ^ (r + 1) := by positivity
      have h2 : 0 < q * 10 ^ (r + 1) := Nat.mul_pos (by omega) h1
      omega
    have hwx : word x = word (x / 10) ++ [x % 10] := by
      unfold word
      rw [Nat.digits_def' (by decide : 1 < 10) hx_pos, List.reverse_cons]
    rw [hwx]
    exact hih.trans (List.prefix_append _ _)


private lemma missing_proper_prefix_locks_parity_and_digit {m c k : ℕ} (hm : 1 ≤ m)
    (hmiss : ∀ i ≥ 1, a i ≠ m)
    (hpre : word m ++ [c] <+: word (a (k + 1))) :
    ((tape (terms k)).length + (word m).length) % 2 = 0 ∧ c = 0 := by
  obtain ⟨t,ht⟩ := hpre
  have eq : W k = word m ++ (c :: t) := by
    rw [W,←ht,List.append_assoc,List.singleton_append]
  have l : (word m).length < (W k).length := by rw [eq];simp
  obtain ⟨p,v⟩ := prefix_proper_forces_even_zero hm ⟨_,eq.symm⟩ l
    (fun i _ => hmiss _ (Nat.succ_pos i))
  rw [eq,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self,List.getD_cons_zero] at v
  exact ⟨p,v⟩

theorem verified : OMA.R_oeis_a303462_R1_H2_R8.H1 := by
  intro m k t hm hmiss hlo hhi
  have ht : 1 ≤ t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    subst ht0
    simp only [pow_zero, mul_one] at hlo hhi
    exact hmiss (k + 1) (by omega) (by omega)
  let x := a (k + 1)
  let q := x / 10 ^ (t - 1)
  let c := q % 10
  have hpow_pos : 0 < 10 ^ (t - 1) := by positivity
  have hpow_split : 10 ^ t = 10 * 10 ^ (t - 1) := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
  have hq_lo : 10 * m ≤ q := by
    dsimp [q, x]
    rw [Nat.le_div_iff_mul_le hpow_pos]
    have : 10 * m * 10 ^ (t - 1) = m * 10 ^ t := by rw [hpow_split]; ring
    omega
  have hq_hi : q < 10 * m + 10 := by
    dsimp [q, x]
    rw [Nat.div_lt_iff_lt_mul hpow_pos]
    have : (10 * m + 10) * 10 ^ (t - 1) = (m + 1) * 10 ^ t := by rw [hpow_split]; ring
    omega
  have hq_pos : 1 ≤ q := by omega
  have hq_div : q / 10 = m := by omega
  have hwq : word q = word m ++ [c] := by
    unfold word
    have hdef := Nat.digits_def' (b := 10) (n := q) (by decide) (by omega)
    rw [hdef, hq_div, List.reverse_cons]
  have hq_cone_lo : q * 10 ^ (t - 1) ≤ x := by
    dsimp [q]; exact Nat.div_mul_le_self x (10 ^ (t - 1))
  have hq_cone_hi : x < (q + 1) * 10 ^ (t - 1) := by
    dsimp [q]
    have hdm := Nat.div_add_mod x (10 ^ (t - 1))
    have hml := Nat.mod_lt x hpow_pos
    have : (x / 10 ^ (t - 1) + 1) * 10 ^ (t - 1) = 10 ^ (t - 1) * (x / 10 ^ (t - 1)) + 10 ^ (t - 1) := by ring
    omega
  have hpre_q : word q <+: word x := benford_cone_prefix (t - 1) q x hq_pos hq_cone_lo hq_cone_hi
  rw [hwq] at hpre_q
  obtain ⟨hpar, hc0⟩ := missing_proper_prefix_locks_parity_and_digit hm hmiss hpre_q
  refine ⟨ht, ?_, hc0⟩
  rw [digitStr_eq_tape_terms k]
  have hlen_m : (word m).length = (Nat.digits 10 m).length := by unfold word; rw [List.length_reverse]
  omega

end Cone22
#print axioms Cone22.verified
