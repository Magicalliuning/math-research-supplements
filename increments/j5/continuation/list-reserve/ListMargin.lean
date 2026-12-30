import ListStrict
import ListSpectral

/-! For any failed certificate with a real trace-one witness, there is a
normalized spectrum of the prescribed multiplicities whose strict
negative price equals minus a uniform white-noise reserve. -/
noncomputable section
open Matrix Set
namespace Qutrit.CommonList

def adjust (x : Spec) (c ε : ℝ) : Spec := fun i => c * x i + ε

theorem adjust_gap (x : Spec) (c ε : ℝ) (j : Fin 8) :
    gaps (adjust x c ε) j = c * gaps x j := by
  unfold gaps adjust; ring

theorem adjust_bill (b : Fees) (x : Spec) (c ε : ℝ) :
    bill b (adjust x c ε) = c * bill b x := by
  change (∑ i : Fin 8, gaps (adjust x c ε) i * b i) = c * ∑ i, gaps x i * b i
  simp only [adjust_gap,mul_assoc,Finset.mul_sum]

theorem adjust_feasible {x : Spec} (hx : Feasible x) {c ε : ℝ} (hc : 0 ≤ c) (he : 0 ≤ ε) :
    Feasible (adjust x c ε) := by
  have hpos (d e : Fin 9) (h : (H x d e).PosSemidef) :
      (H (adjust x c ε) d e).PosSemidef := by
    apply (halfForm_psd ..).mpr
    intro p
    have hp := (halfForm_psd _ _ _).mp h p
    rw [halfForm_price] at hp
    rw [halfForm_price, adjust_bill]
    change 0 ≤ (c*x 8 + ε) * mass p - c * bill (charge d e p) x
    linear_combination mul_nonneg hc hp + mul_nonneg he (mass_nonneg p)
  exact ⟨fun _ _ hij => add_le_add_left (mul_le_mul_of_nonneg_left (hx.1 hij) hc) _,
    fun i => add_nonneg (mul_nonneg hc (hx.2.1 i)) he,hpos _ _ hx.2.2.1,hpos _ _ hx.2.2.2⟩

def Reserve (S : Mask) (b : Fees) (y : Spec) (ε : ℝ) : Prop :=
  0 < ε ∧ Feasible y ∧ (∑ i, y i) = 1 ∧
  Feasible (fun i => y i - ε) ∧ ε < y 8 ∧
  (∀ i, 0 < gaps y i ↔ i ∈ S) ∧ y 8 - bill b y = -ε

theorem reserve_iff (S : Mask) (b : Fees) :
    b ∉ Envelope S ↔ ∃ y ε, Reserve S b y ε := by
  constructor
  · intro h
    obtain ⟨x,hx,hbad⟩ := exact_support_return h
    let δ := (bill b x - x 8)/2
    have hd : 0 < δ := half_pos (sub_pos.mpr hbad)
    have ht : 0 ≤ ∑ i, x i := Finset.sum_nonneg (fun i _ => hx.1.2.1 i)
    let c := ((∑ i, x i) + 9*δ)⁻¹
    have hc : 0 < c := by unfold c; positivity
    have hε := mul_pos hc hd
    refine ⟨adjust x c (c*δ),c*δ,hε,adjust_feasible hx.1 hc.le hε.le,?_,?_,?_,?_,?_⟩
    · simp only [adjust,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      have hi : c * ((∑ i, x i) + 9*δ) = 1 :=
        inv_mul_cancel₀ (show 0 < (∑ i, x i) + 9*δ by positivity).ne'
      linarith only [hi]
    · have he : (fun i => adjust x c (c*δ) i - c*δ) = c • x := by
        funext i
        exact add_sub_cancel_right _ _
      rw [he]
      exact hx.1.scale hc.le
    · change c*δ < c*x 8 + c*δ
      exact lt_add_of_pos_left _ (mul_pos hc hx.2.1)
    · intro i
      rw [adjust_gap,mul_pos_iff_of_pos_left hc]
      exact hx.2.2.2.2 i
    · rw [adjust_bill]
      unfold adjust δ
      ring
  · rintro ⟨y,ε,hε,hy,_,_,_,hS,hb⟩ he
    have hm : usesGaps S y := by
      intro i hi
      exact le_antisymm (le_of_not_gt (mt (hS i).mp hi))
        (sub_nonneg.mpr (hy.1 (Fin.castSucc_le_succ i)))
    have h := envelope_valid he y hy hm
    linarith

theorem actual_reserve {S : Mask} {V : Frame} {w : Spec} (ha : Actual V w)
    (h : prefixFee w ∉ Envelope S) :
    ∃ y ε, Reserve S (prefixFee w) y ε ∧ (∑ i, y i * w i) = -ε ∧
      ¬ Sep (orbit V y) := by
  obtain ⟨y,ε,hr⟩ := (reserve_iff S _).mp h
  have hp : ∑ i, y i * w i = -ε :=
    (prefix_price y ha.2.2.1).trans hr.2.2.2.2.2.2
  exact ⟨y,ε,hr,hp,returns_bad ha.1 ha.2.2.2 (hp.trans_lt (neg_neg_of_pos hr.1))⟩

#print axioms adjust_feasible
#print axioms reserve_iff
#print axioms actual_reserve
end Qutrit.CommonList
