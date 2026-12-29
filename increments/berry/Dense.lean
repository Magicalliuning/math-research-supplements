import Grid
import Frontier
-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- A strict real violation survives a common-denominator approximation.
namespace BerryGrid
open Filter Topology
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (exchange)
noncomputable section

lemma cont (n : ℕ) (a b c d : ℝ → ℝ) (x : ℝ)
    (ha : ContinuousAt a x) (hb : ContinuousAt b x)
    (hc : ContinuousAt c x) (hd : ContinuousAt d x)
    (h₁ : 0 < a x) (h₂ : 0 < b x) (h₃ : 0 < c x) (h₄ : 0 < d x) :
    ContinuousAt (fun y => BerryShift.gap n (a y) (b y) (c y) (d y)) x := by
  induction n generalizing a b c d with
  | zero =>
    simp only [BerryShift.gap,pullFirst,pullSecond,value,mul_zero,add_zero,mul_one]
    exact (ha.div (ha.add hb) (add_pos h₁ h₂).ne').sub (hc.div (hc.add hd) (add_pos h₃ h₄).ne')
  | succ n ih =>
    have u := ih (fun y => a y+1) b c d (ha.add continuousAt_const) hb hc hd
      (by simpa using add_pos h₁ one_pos) h₂ h₃ h₄
    have v := ih a (fun y => b y+1) c d ha (hb.add continuousAt_const) hc hd h₁
      (by simpa using add_pos h₂ one_pos) h₃ h₄
    have w := ih a b (fun y => c y+1) d ha hb (hc.add continuousAt_const) hd h₁ h₂
      (by simpa using add_pos h₃ one_pos) h₄
    have z := ih a b c (fun y => d y+1) ha hb hc (hd.add continuousAt_const) h₁ h₂ h₃
      (by simpa using add_pos h₄ one_pos)
    have abc := ha.add hb
    have cdc := hc.add hd
    have ap := (add_pos h₁ h₂).ne'
    have cp := (add_pos h₃ h₄).ne'
    have e : ContinuousAt (fun y =>
      a y/(a y+b y)*max (BerryShift.gap n (a y+1) (b y) (c y) (d y)) 0 +
      b y/(a y+b y)*max (BerryShift.gap n (a y) (b y+1) (c y) (d y)) 0 -
      (c y/(c y+d y)*max (-BerryShift.gap n (a y) (b y) (c y+1) (d y)) 0 +
       d y/(c y+d y)*max (-BerryShift.gap n (a y) (b y) (c y) (d y+1)) 0)) x :=
      (((ha.div abc ap).mul (u.max continuousAt_const)).add
        ((hb.div abc ap).mul (v.max continuousAt_const))).sub
        (((hc.div cdc cp).mul (w.neg.max continuousAt_const)).add
          ((hd.div cdc cp).mul (z.neg.max continuousAt_const)))
    apply e.congr
    filter_upwards [abc.eventually (lt_mem_nhds (add_pos h₁ h₂)),
      cdc.eventually (lt_mem_nhds (add_pos h₃ h₄))] with y h₅ h₆
    exact (exchange n (a y) (b y) (c y) (d y) h₅ h₆).symm

lemma nearby (f : ℝ → ℝ) (x z : ℝ) (hx : 0 < x) (hu : x < z)
    (hc : ContinuousAt f x) (hn : f x < 0) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ x < (a:ℝ)/b ∧ (a:ℝ)/b < z ∧ f ((a:ℝ)/b) < 0 := by
  have v : ∀ᶠ y in 𝓝 x, f y < 0 := hc.eventually (gt_mem_nhds hn)
  obtain ⟨ε,hε,w⟩ := Metric.eventually_nhds_iff.mp v
  obtain ⟨q,lo,hi⟩ := exists_rat_btwn (show x < min z (x+ε) from lt_min hu (by linarith))
  have nq : 0 < q := by exact_mod_cast (hx.trans lo)
  have num : 0 < q.num := Rat.num_pos.mpr nq
  have hd : 0 < q.den := q.den_pos
  have he : (q.num.toNat:ℝ) / q.den = (q:ℝ) := by
    rw [Rat.cast_def]
    have hn' : (q.num.toNat:ℝ) = (q.num:ℝ) := by exact_mod_cast Int.toNat_of_nonneg num.le
    rw [hn']
  refine ⟨q.num.toNat,q.den,by omega,hd,?_,?_,?_⟩
  · rwa [he]
  · rw [he]; exact (lt_min_iff.mp hi).1
  rw [he]
  apply w
  rw [Real.dist_eq,abs_of_pos (sub_pos.mpr lo)]
  linarith [(lt_min_iff.mp hi).2]

end
end BerryGrid
