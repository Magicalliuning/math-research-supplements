import Allowance

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryAllowance
open BerryCrossing
open OMA.S_finance_berry_two_armed_bandit
open BerryShift (BadStep frontier_iff first_flip)
open BerryLattice (restriction Resonant)
noncomputable section

lemma dominates (h : ℕ) (p s t : ℝ) (i f : ℕ)
    (hp : 0 < p) (hp' : p < 1) (hs : 0 < s) (hst : s ≤ t) (hf : f ≤ i)
    (hgood : (f:ℝ)+h*p ≤ i*(1-p))
    (Y : Arm) (hy : valid Y) :
    gap h (post p t i f) Y ≤ gap h (post p s i f) Y := by
  have ht := hs.trans_le hst
  have a := post_ok hp hp' hs hf
  have b := post_ok hp hp' ht hf
  have e : mass (post p s i f) ≤ mass (post p t i f) := by
    rw [post_mass,post_mass]; linarith
  have u : (post p t i f).1 * (mass (post p s i f)+h) ≤
      (post p s i f).1 * (mass (post p t i f)+h) := by
    rw [post_mass,post_mass]
    simp only [post]
    linarith only [mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr hgood)]
  exact BerryShift.matched h _ _ _ _ _ _ a.1 a.2 b.1 b.2 hy.1 hy.2 e u

theorem short_rival (h i j : ℕ) (p s t : ℝ) (hp : 0 < p) (hp' : p < 1)
    (hs : 0 < s) (hst : s ≤ t) (hd : Defect h i j p s t) :
    (j:ℝ)*(1-p) < h*p := by
  obtain ⟨_,hi,_,_,bad⟩ := hd
  have ht := hs.trans_le hst
  have a : valid (run p t i) := post_ok hp hp' ht (Nat.zero_le _)
  have b : valid (run p s j) := post_ok hp hp' hs (Nat.zero_le _)
  have u : valid (run p s i) := post_ok hp hp' hs (Nat.zero_le _)
  have hm : mean (run p t i) ≤ mean (run p s i) :=
    post_shift hs hst (by simp; positivity)
  have hbonus : debit h (run p s i) (run p t j) < debit h (run p t i) (run p s j) := by
    have lo : 0 ≤ (mean (run p s i)-mean (run p t i)) *
        (credit h (run p t i) (run p s j) - debit h (run p t i) (run p s j)) :=
      mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr (own_bonus_order h a b))
    exact sub_pos.mp (pos_of_mul_pos_right (lo.trans_lt bad) (sub_nonneg.mpr u.mean_lt.le))
  by_contra! le
  have order : gap h (fail (run p t i)) (run p s j) ≤ gap h (fail (run p s i)) (run p s j) := by
    unfold run
    rw [post_fail,post_fail]
    apply dominates _ _ _ _ _ _ hp hp' hs hst (by omega) _ _ b
    push_cast
    linarith only [hi,le,show 0 ≤ (j:ℝ)/s by positivity]
  have opp := dominates h p s t j 0 hp hp' hs hst (Nat.zero_le _)
    (by simpa using le) (fail (run p s i)) u.fail_ok
  rw [gap_neg h (fail (run p s i)) _,gap_neg h (fail (run p s i)) _] at opp
  exact hbonus.not_ge (max_le_max_right _ (order.trans (neg_le_neg_iff.mp opp)))

lemma earlier_of_minimal {n : ℕ}
    (minimal : ∀ k < n, ¬ ∃ a b c d : ℝ, BadStep k a b c d) :
    Earlier (n+1) := by
  intro h hh A B ha hb hmass hmean
  by_contra! bad
  have h₁ := weak_at_mass h (prior_ok hb.mean_pos hb.mean_lt ha.mass_pos)
    hb ha (prior_mass ..) (by rwa [prior_mean _ ha.mass_pos])
  have hs := lt_of_le_of_ne hmass (by
    intro eq
    rw [eq, prior_self hb,gap_self] at h₁
    exact bad.not_ge h₁)
  have hnew := h₁.trans_lt bad
  let p := mean B
  have hp := hb.mean_pos
  have hv : 0 < 1-p := sub_pos.mpr hb.mean_lt
  have hm : p * mass A + (1-p) * mass A = mass A := by ring
  have e : p * mass A / (p * mass A+(1-p)*mass A) = B.1/(B.1+B.2) := by
    rw [hm,mul_div_cancel_right₀ _ ha.mass_pos.ne']; rfl
  obtain ⟨k,hk,z⟩ := first_flip h _ _ _ _
    (mul_pos hp ha.mass_pos) (mul_pos hv ha.mass_pos) hb.1 hb.2
    (show p*mass A+(1-p)*mass A < B.1+B.2 by rw [hm]; exact hs) e hnew
  exact minimal k (by omega) ⟨_,_,_,_,z⟩

theorem concentrated :
    (∀ (N : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d → a + b ≤ c + d →
    c / (c + d) ≤ a / (a + b) → pullSecond N a b c d ≤ pullFirst N a b c d) ↔
    ¬ ∃ (k : ℕ) (a b c d : ℝ), BadStep k a b c d ∧
      3 < ((k:ℝ)+1)*(1-c/(c+d)) ∧ Resonant (k+1) (1-c/(c+d)) (c+d) ∧
      ∃ h i j : ℕ, h+1+i+j = k+1 ∧ Defect h i j (c/(c+d)) (a+b) (c+d) ∧
      (j:ℝ)*(1-c/(c+d)) < h*(c/(c+d)) ∧
      (((k:ℝ)+1)*(c/(c+d)) ≤ 1 → j = 0) := by
  classical
  rw [frontier_iff]
  constructor
  · rintro all ⟨k,a,b,c,d,bad,_⟩
    exact all ⟨k,a,b,c,d,bad⟩
  intro none someBad
  let k := Nat.find someBad
  have early : Earlier (k+1) := earlier_of_minimal (fun _ h => Nat.find_min someBad h)
  obtain ⟨a,b,c,d,r⟩ := Nat.find_spec someBad
  have bad : BadStep k a b c d := r
  have R := restriction bad
  obtain ⟨ha,hb,hc,hd,hs,he,_,prev,drop⟩ := r
  have x : valid (a,b) := ⟨ha,hb⟩
  have y : valid (c,d) := ⟨hc,hd⟩
  have hp := y.mean_pos
  have hp' := y.mean_lt
  have g := (BerryShift.flip k a b c d ha hb hc hd he prev).mpr drop
  have gn : gap (k+1) (prior (mean (c,d)) (mass (a,b))) (prior (mean (c,d)) (mass (c,d))) < 0 := by
    rw [prior_self y,show mean (c,d)=mean (a,b) from he.symm,prior_self x]
    exact g
  obtain ⟨h,i,j,ex,charge⟩ :=
    failure_witness (k+1) _ _ _ hp hp' x.mass_pos hs.le early gn
  have short := short_rival _ _ _ _ _ _ hp hp' x.mass_pos hs.le charge
  refine none ⟨k,a,b,c,d,bad,R.1,R.2,h,i,j,ex,charge,short,?_⟩
  intro low
  change ((k:ℝ)+1)*mean (c,d) ≤ 1 at low
  have ht : (h:ℝ)+1+i+j=(k:ℝ)+1 := by exact_mod_cast ex
  have hv := mul_le_mul_of_nonneg_right (show (h:ℝ)+j ≤ (k:ℝ)+1 by linarith) hp.le
  have hj : (j:ℝ) < 1 := by linarith only [short,hv,low]
  have : j < 1 := by exact_mod_cast hj
  omega

end
end BerryAllowance
#print axioms BerryAllowance.short_rival
#print axioms BerryAllowance.concentrated
