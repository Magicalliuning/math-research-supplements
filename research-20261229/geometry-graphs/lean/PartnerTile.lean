import PartnerRepair

noncomputable section
open MeasureTheory Set
namespace CentralInterval

variable {R : ℝ} {f g : ℝ → ℝ}

lemma pstrip (hg : Continuous g) (h : Partners R f g)
    (l r c : ℝ) (hl : -R ≤ l) (hr : r ≤ R) (hlr : l ≤ r)
    (hc : c ∈ Icc (-R) R) (ha : -R ≤ -c-r) (hb : -c-l ≤ R) :
    0 ≤ (∫ x in l..r, g x) + (∫ x in -c-r..-c-l, g x) + (r-l)*f c := by
  have hs : 0 ≤ ∫ x in l..r, g x + g (-c-x) + f c := by
    apply intervalIntegral.integral_nonneg hlr
    intro x hx
    obtain ⟨hx,hx'⟩ := hx
    linarith only [h c hc x ⟨by linarith,by linarith⟩ (-c-x) ⟨by linarith,by linarith⟩ (by ring)]
  have h₁ : Continuous (fun x => g (-c-x)) := by fun_prop
  rw [intervalIntegral.integral_add ((show Continuous (fun x => g x + g (-c-x)) from hg.add h₁).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_add (hg.intervalIntegrable _ _) (h₁.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left,intervalIntegral.integral_const,smul_eq_mul] at hs
  exact hs

private lemma ptile (hg : Continuous g) (h : Partners R f g)
    (s t l : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hs' : s ≤ R) (ht' : t ≤ R)
    (hl : -R ≤ l) (hr : l+(s+t) ≤ R) :
    0 ≤ (∫ x in l..l+(s+t), g x) + (∫ x in -(l+(s+t))..-l, g x) +
        (s*f t+t*f (-s)) := by
  have h₁ := pstrip hg h l (l+s) t hl (by linarith) (by linarith) ⟨by linarith,ht'⟩
    (by linarith) (by linarith)
  have h₂ := pstrip hg h (l+s) (l+(s+t)) (-s) (by linarith) hr (by linarith)
    ⟨by linarith,by linarith⟩ (by linarith) (by linarith)
  rw [show -t-(l+s) = -(l+(s+t)) by ring] at h₁
  rw [show - -s-(l+(s+t)) = -t-l by ring,show - -s-(l+s) = -l by ring] at h₂
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) l (l+s)) (hg.intervalIntegrable _ (l+(s+t)))
  have hb := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) (-(l+(s+t))) (-t-l)) (hg.intervalIntegrable _ (-l))
  linarith

lemma ptiles (hg : Continuous g) (h : Partners R f g)
    (s t l : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hs' : s ≤ R) (ht' : t ≤ R)
    (hl : -R ≤ l) (k : ℕ) (hr : l+k*(s+t) ≤ R) :
    0 ≤ (∫ x in l..l+k*(s+t), g x) + (∫ x in -(l+k*(s+t))..-l, g x) +
        k*(s*f t+t*f (-s)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast at hr ⊢
    have hkl : -R ≤ l+k*(s+t) := by
      have : 0 ≤ (k:ℝ)*(s+t) := by positivity
      linarith
    specialize ih (by linarith)
    have ht₀ := ptile hg h s t (l+k*(s+t)) hs ht hs' ht' hkl (by linarith)
    rw [show l+k*(s+t)+(s+t) = l+((k:ℝ)+1)*(s+t) by ring] at ht₀
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) l (l+k*(s+t)))
      (hg.intervalIntegrable _ (l+((k:ℝ)+1)*(s+t)))
    have hb := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) (-(l+((k:ℝ)+1)*(s+t))) (-(l+k*(s+t))))
      (hg.intervalIntegrable _ (-l))
    linarith

private lemma pfit (hR : 0 < R) {L : ℝ} (hl : 0 < L) (hr : L ≤ 2*R) :
    ∃ k : ℕ, 0 < (k:ℝ) ∧ R ≤ k * L ∧ k * L ≤ 2*R := by
  let k := ⌊2*R/L⌋₊
  have hlo : (k:ℝ)*L ≤ 2*R := (le_div_iff₀ hl).mp (Nat.floor_le (by positivity))
  have hhi : 2*R < ((k:ℝ)+1)*L := (div_lt_iff₀ hl).mp (Nat.lt_floor_add_one _)
  have hk : 0 < (k:ℝ) := by
    by_contra! hh
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hh hl.le]
  have hp : 1 ≤ k := Nat.succ_le_of_lt (by exact_mod_cast hk)
  have hp' : (1 : ℝ) ≤ k := by exact_mod_cast hp
  exact ⟨k,hk,by nlinarith [mul_le_mul_of_nonneg_right hp' hl.le],hlo⟩

theorem partner_two_atom (hf : Continuous f) (hg : Continuous g) (h : Partners R f g)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hs' : s ≤ R) (ht' : t ≤ R) :
    0 ≤ s*(f t+(mass f R+4*mass g R)/(2*R))+
        t*(f (-s)+(mass f R+4*mass g R)/(2*R)) := by
  have hR : 0 < R := hs.trans_le hs'
  obtain ⟨k,hk,hl,hr⟩ := pfit hR (L := s+t) (by linarith) (by linarith)
  let q := -R+k*(s+t)
  have hp : 0 ≤ q := by unfold q; linarith
  have hq : q ≤ R := by unfold q; linarith
  have htt := ptiles hg h s t (-R) hs.le ht.le hs' ht' le_rfl k hq
  change 0 ≤ (∫ x in -R..q, g x) + (∫ x in -q..- -R, g x) + _ at htt
  rw [neg_neg] at htt
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) (-R) (-q)) (hg.intervalIntegrable (-q) q)
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) (-R) (-q)) (hg.intervalIntegrable (-q) R)
  have hu : 0 ≤ mass g R+mass g q+k*(s*f t+t*f (-s)) := by
    unfold mass
    linarith only [htt,h₁,h₂]
  have hd := repair_partners hf hg h hR q hp hq
  rw [show R+q=k*(s+t) by unfold q; ring] at hd
  apply nonneg_of_mul_nonneg_right _ hk
  field_simp
  linarith only [hd,mul_nonneg hR.le hu]

#print axioms ptiles
#print axioms partner_two_atom
end CentralInterval
