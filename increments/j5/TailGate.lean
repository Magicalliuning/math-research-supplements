import FlagChoice

/-! Exact elimination of the three state increments for the uniform
completion question. This is a reduction, not a proof of the remaining
negative-tail inequality. -/
noncomputable section
namespace Qutrit.TailSix
open U117 U126

def UniformFour : Prop :=
  ∀ a b d : ℝ, b ≤ a → d ≤ b → 0 ≤ d → a^2+b^2+d^2+a*b*d ≤ 4 →
    ∀ x, FixedFour a b d x → ASep x

def TailGate : Prop :=
  ∀ (V : Frame) (w : Spec), Unitary V → Monotone w → total w = 1 → Block V w →
    w 2 < 0 → 2*(-w 0)*(-w 1) < loss w → loss w < -w 1 →
      score3 (-w 0) (-w 1) (loss w) ≤ 1

theorem flag_failure {V : Frame} {w : Spec} (hv : Unitary V)
    (ho : Monotone w) (hw : total w = 1) (hb : Block V w)
    (h2 : w 2 < 0) (hgate : 2*(-w 0)*(-w 1) < loss w) (ht : loss w < -w 1)
    (hs : 1 < score3 (-w 0) (-w 1) (loss w)) :
    ∃ a b d, b ≤ a ∧ d ≤ b ∧ 0 < d ∧ a^2+b^2+d^2+a*b*d = 4 ∧
      FixedFour a b d (flagged a b d w) ∧ Feasible (flagged a b d w) ∧
      price (flagged a b d w) w < 0 ∧ ¬ Sep (orbit V (flagged a b d w)) := by
  have h1 := (ho (show (1 : Fin 9) ≤ 2 by decide)).trans_lt h2
  have h0 := (ho (show (0 : Fin 9) ≤ 1 by decide)).trans_lt h1
  have hl : 0 < loss w := (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (neg_pos.mpr h0)) (neg_pos.mpr h1)).trans hgate
  obtain ⟨a,b,d,ha,hb',hd,he,hp⟩ := selected hl ht.le
    (neg_le_neg (ho (by decide : (0 : Fin 9) ≤ 1))) hgate hs
  have hf := flag_fixed ha hb' hd.le ho hw h2
  have hn : price (flagged a b d w) w < 0 := by rw [flag_price,hw]; linarith
  exact ⟨a,b,d,ha,hb',hd,he,hf,(all_pencils ha hb' hd.le).mpr he.le _ hf,
    hn,returns_bad hv hb hn⟩

theorem tail_bound (h : TailGate) {a b d : ℝ} (ha : b ≤ a) (hb : d ≤ b) (hd : 0 ≤ d)
    (hf : Feasible (triple a b d)) {V : Frame} {w : Spec} (hv : Unitary V)
    (ho : Monotone w) (hw : total w = 1) (hbl : Block V w) :
    a * negPart w 0 + b * negPart w 1 + d * loss w ≤ 1 := by
  by_contra! hn
  have h3 := third_gate hf hd (disk V w hv ho hw hbl) hn
  have h2 := third_neg ho (lt_of_le_of_lt
    (mul_nonneg (mul_nonneg (by norm_num) (le_max_left _ _)) (le_max_left _ _)) h3)
  have h1 := (ho (show (1 : Fin 9) ≤ 2 by decide)).trans_lt h2
  have h0 := (ho (show (0 : Fin 9) ≤ 1 by decide)).trans_lt h1
  unfold negPart at hn h3
  rw [max_eq_right (neg_nonneg.mpr h0.le),max_eq_right (neg_nonneg.mpr h1.le)] at hn h3
  rcases lt_or_ge (loss w) (-w 1) with ht|ht
  · have hl : 0 < loss w := (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (neg_pos.mpr h0)) (neg_pos.mpr h1)).trans h3
    exact (h V w hv ho hw hbl h2 h3 ht).not_gt
      (strict_score hf (neg_pos.mpr h0) (neg_pos.mpr h1) hl hn)
  · exact hn.not_ge (large_tail ha hb hd hf hv ho hw hbl h2 ht)

theorem uniform_iff : UniformFour ↔ TailGate := by
  constructor
  · intro h V w hv ho hw hb h2 h3 ht
    by_contra! hs
    obtain ⟨a,b,d,ha,hb',hd,he,hf,_,_,hn⟩ := flag_failure hv ho hw hb h2 h3 ht hs
    exact hn (h a b d ha hb' hd.le he.le _ hf V hv)
  · intro h a b d ha hb hd hc x hx
    apply (spectral_iff ((all_pencils ha hb hd).mpr hc _ hx)).mpr
    intro V w hv ho hw hbl
    apply le_trans _ (lower_price hx w)
    have hm := tail_bound h ha hb hd ((triple_test ha hb hd).mpr hc) hv ho hw hbl
    have h0 : -w 0 ≤ negPart w 0 := le_max_right _ _
    have h1 : -w 1 ≤ negPart w 1 := le_max_right _ _
    rw [total,hw]
    linarith only [hm,mul_le_mul_of_nonneg_left h0 ((hd.trans hb).trans ha),
      mul_le_mul_of_nonneg_left h1 (hd.trans hb)]

theorem tail_to_counterexample {V : Frame} {w : Spec} (hv : Unitary V)
    (ho : Monotone w) (hw : total w = 1) (hb : Block V w)
    (h2 : w 2 < 0) (hgate : 2*(-w 0)*(-w 1) < loss w) (ht : loss w < -w 1)
    (hs : 1 < score3 (-w 0) (-w 1) (loss w)) :
    ∃ x, Feasible x ∧ total x = 1 ∧ ¬ Sep (orbit V x) := by
  obtain ⟨_,_,_,_,_,_,_,_,hf,_,hn⟩ := flag_failure hv ho hw hb h2 hgate ht hs
  exact normalize_bad hf hn

#check uniform_iff
#print axioms flag_failure
#print axioms tail_bound
#print axioms uniform_iff
#print axioms tail_to_counterexample
end Qutrit.TailSix
