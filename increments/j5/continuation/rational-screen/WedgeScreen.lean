import ScreenedMasks

/-! Eliminate the real parameter in the strengthened centered
purity test. This leaves only rational polynomial comparisons. -/
noncomputable section
namespace Qutrit.FixedPrice
open Qutrit.CommonList

theorem eliminate_gain {M D E : ℝ} (hm : 0 ≤ M) (hu : M ≤ 1) (hd : 0 < D) :
    (∀ c : ℝ, 0 ≤ c → c ≤ 1/96 → (32*c)^2*M ≤ 81*(1-M) → c*D < E) ↔
    0 < E ∧ (D < 96*E ∨ 81*(1-M)*D^2 < 1024*M*E^2) := by
  constructor
  · intro h
    have he : 0 < E := by
      simpa using h 0 le_rfl (by norm_num) (by linarith only [hu])
    refine ⟨he,?_⟩
    by_contra! hn
    have hc : E/D ≤ 1/96 := by
      rw [div_le_iff₀ hd]
      linarith only [hn.1]
    have hr : (32*(E/D))^2*M ≤ 81*(1-M) := by
      rw [← mul_div_assoc,div_pow,div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos hd)]
      linarith only [hn.2]
    have hh := h (E/D) (div_pos he hd).le hc hr
    rw [div_mul_cancel₀ _ hd.ne'] at hh
    exact lt_irrefl E hh
  · rintro ⟨he,h⟩ c hc hc' hr
    rcases h with h|h
    · linarith only [h,mul_le_mul_of_nonneg_right hc' hd.le]
    by_contra! hn
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hn 2) hm
    linarith only [h,hh,mul_le_mul_of_nonneg_right hr (sq_nonneg D)]

def edge (q : Rates) : ℚ := q 8 * (1-q 8)
def excess (q : Rates) : ℚ := (∑ i, q i^2) - (q 8+(1-q 8)^2/8)
def expensive (q : Rates) : Prop :=
  0 < excess q ∧ (edge q < 96*excess q ∨
    81*(1-q 8)*edge q^2 < 1024*q 8*excess q^2)

instance (q : Rates) : Decidable (expensive q) := by unfold expensive; infer_instance

theorem last_interval {V : Frame} {q : Rates} (h : Regular V q) :
    0 < realRates q 8 ∧ realRates q 8 < 1 := by
  have hu : (realRates q 8)^2 ≤ squareSum (realRates q) :=
    Finset.single_le_sum (f:=fun i => (realRates q i)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have he : (∑ i, realRates q i) ≤ ∑ _i : Fin 9, realRates q 8 :=
    Finset.sum_le_sum fun i _ => h.1.2.1 (Fin.le_last i)
  rw [h.1.2.2.1,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  norm_num at he
  exact ⟨by linarith,by nlinarith only [hu,h.2.2.2]⟩

theorem expensive_iff {V : Frame} {q : Rates} (h : Regular V q) :
    expensive q ↔ HardRates V q := by
  obtain ⟨hm,hu⟩ := last_interval h
  let M := realRates q 8
  let E := squareSum (realRates q) - (M+(1-M)^2/8)
  let D := M*(1-M)
  have he : (excess q : ℝ) = E := by simp [excess,E,M,squareSum,realRates]
  have hd : (edge q : ℝ) = D := by simp [edge,D,M,realRates]
  have eq : expensive q ↔ 0 < E ∧ (D < 96*E ∨ 81*(1-M)*D^2 < 1024*M*E^2) := by
    rw [← he,← hd]
    unfold expensive M realRates
    norm_cast
  rw [eq,← eliminate_gain hm.le hu.le (mul_pos hm (sub_pos.mpr hu))]
  constructor
  · intro hh
    refine ⟨h,?_⟩
    intro c hc hc' hr
    have hx := hh c hc hc' hr
    unfold E M at hx
    linarith only [hx]
  · intro hh c hc hc' hr
    have hx := hh.2 c hc hc' hr
    unfold E M
    linarith only [hx]

theorem mask_screened :
    Problem ↔ ∀ V q, Regular V q → expensive q →
      ∀ T ∈ selected (prefixFee (realRates q)), ShortTest T (prefixFee (realRates q)) 11 := by
  rw [rational_tests]
  exact ⟨fun h V q hh he => h V q ((expensive_iff hh).mp he),
    fun h V q hh => h V q hh.1 ((expensive_iff hh.1).mpr hh)⟩

#print axioms eliminate_gain
#print axioms last_interval
#print axioms expensive_iff
#print axioms mask_screened
end Qutrit.FixedPrice
