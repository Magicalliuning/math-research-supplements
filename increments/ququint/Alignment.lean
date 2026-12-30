import Extremal

/-!
# A weighted coherence bound with separately chosen modulations
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
namespace QuquintAlignment
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset QuquintDeficit
open OMA.P_two_ququint_maximal_stabilizer_entropy_R2_H1
noncomputable section

def L (ψ : F2 → ℂ) := ∑ x, ‖ψ x‖
def B (ψ : F2 → ℂ) (u : F2) := ∑ x, ‖ψ (x+u)‖ * ‖ψ x‖
def overlap (ψ : F2 → ℂ) := ∑ u ∈ S, (B ψ u)^2
def chosen (ψ : F2 → ℂ) (f : F2 → F2) := ∑ u ∈ S, power ψ u (f u)
def off (ψ : F2 → ℂ) := ∑ u ∈ S, ∑ w ∈ S, ‖G ψ u w‖^2
def V (ψ : F2 → ℂ) :=
  2 * ∑ u ∈ S, (C ψ u - (1-C ψ 0)/24)^2

lemma bsum (ψ : F2 → ℂ) (hn : IsNormalized ψ) : (∑ u ∈ S, B ψ u) = (L ψ)^2 - 1 := by
  have total : (∑ u, B ψ u) = (L ψ)^2 := by
    unfold B L
    rw [sum_comm,pow_two,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul]
    congr 1
    exact Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl
  have h : B ψ 0 = 1 := by simpa [B,IsNormalized,sq] using hn
  unfold S
  rw [sum_erase_eq_sub (mem_univ _),total,h]

lemma interpolation (ψ : F2 → ℂ) (hn : IsNormalized ψ) (k : ℝ) (hk : 0 ≤ k) :
    2*k - k^2 * C ψ 0 ≤ L ψ ^ 2 := by
  let t := Real.sqrt k
  have ht : t^2=k := Real.sq_sqrt hk
  have ineq (a : ℝ) (ha : 0 ≤ a) :
      0 ≤ 2*t*a - (3*k)*a^2 + k^2*(a^2*a^2) := by
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    rw [← ht]
    calc
      _ ≤ (t*a)*(t*a-1)^2*(t*a+2) := by positivity
      _ = _ := by ring
  have h := sum_nonneg (s := (univ : Finset F2)) (f := fun x =>
      2*t*‖ψ x‖ - (3*k)*‖ψ x‖^2 + k^2*(‖ψ x‖^2*‖ψ x‖^2)) fun x _ =>
        ineq ‖ψ x‖ (norm_nonneg _)
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,
    show ∑ x, ‖ψ x‖^2=1 from hn] at h
  unfold C L
  simp only [add_zero]
  nlinarith only [h,ht,sq_nonneg ((∑ x, ‖ψ x‖)-t)]

lemma below (ψ : F2 → ℂ) (hn : IsNormalized ψ) (k : ℝ) (hk : 1 ≤ k) :
    2*(k-1)*(2*k-k^2*C ψ 0-1) - (k-1)^2 ≤ 24 * overlap ψ := by
  let a := (k-1)/24
  have he (u) : (B ψ u - a)^2 = (B ψ u)^2 - (2*a)*B ψ u + a^2 := by ring
  have h : 0 ≤ ∑ u ∈ S, (B ψ u - a)^2 := by positivity
  simp_rw [he] at h
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,bsum ψ hn,sum_const,sizeS,nsmul_eq_mul] at h
  have g := mul_le_mul_of_nonneg_left (interpolation ψ hn k (by linarith)) (sub_nonneg.mpr hk)
  unfold a at h
  unfold overlap
  push_cast at h
  linarith only [h,g]

lemma above (ψ : F2 → ℂ) (hn : IsNormalized ψ) (f : F2 → F2) (a : ℝ) (ha : 0 < a) :
    2*a*(chosen ψ f - (1-C ψ 0)) ≤ off ψ + 576*a^2 := by
  have mass : (∑ u ∈ S, C ψ u) = 1-C ψ 0 := (proof_H1 ψ hn).1
  have r (u) :
      2*a*(power ψ u (f u)-C ψ u) ≤ (∑ w ∈ S, ‖G ψ u w‖^2) + 24*a^2 := by
    have hx := (band ψ u (f u)).2
    unfold d at hx
    have he : power ψ u (f u) - C ψ u ≤ ∑ w ∈ S, ‖G ψ u w‖ := by linarith
    apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*a)).trans
    calc
      _ = ∑ w ∈ S, (2*a)*‖G ψ u w‖ := mul_sum _ _ _
      _ ≤ ∑ w ∈ S, (‖G ψ u w‖^2+a^2) :=
        sum_le_sum fun w _ => by nlinarith only [sq_nonneg (‖G ψ u w‖-a)]
      _ = _ := by rw [sum_add_distrib,sum_const,sizeS]; norm_num
  have h := sum_le_sum (s := S) fun u _ => r u
  rw [← mul_sum,sum_sub_distrib,mass,sum_add_distrib,sum_const,sizeS,nsmul_eq_mul] at h
  push_cast at h
  unfold chosen off
  linarith only [h]

lemma formula (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    purity ψ = 49/625 + (off ψ + V ψ -
      13/12*(C ψ 0-1/25)*(37/325-C ψ 0)) := QuquintGlobal.formula ψ hn

theorem allStates (ψ : F2 → ℂ) (hn : IsNormalized ψ) (f : F2 → F2) :
    49/625 + V ψ + 13/12*(C ψ 0 - 4389/41600)^2 +
      1519439/39936000000 + (chosen ψ f - overlap ψ / 2)/500 ≤ purity ψ := by
  have h := above ψ hn f (1/1000) (by norm_num)
  have g := below ψ hn (19/2) (by norm_num)
  linarith only [h,g,formula ψ hn]

theorem halfAligned (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hh : ∃ f, overlap ψ / 2 ≤ chosen ψ f) :
    49/625 + 1519439/39936000000 ≤ purity ψ := by
  obtain ⟨f,hf⟩ := hh
  have h0 : 0 ≤ V ψ := by unfold V; positivity
  linarith only [allStates ψ hn f, hf, h0, sq_nonneg (C ψ 0 - 4389/41600)]

theorem reduced (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hc : C ψ 0 ≤ 137/1625) (f : F2 → F2) :
    49/625 + V ψ + 913/12500000 +
      (2/625)*(chosen ψ f - 3/8 * overlap ψ) ≤ purity ψ := by
  have h := above ψ hn f (1/625) (by norm_num)
  have g := below ψ hn 12 (by norm_num)
  linarith only [h,g,formula ψ hn,hc,sq_nonneg (C ψ 0 - 137/1625)]

end
end QuquintAlignment
