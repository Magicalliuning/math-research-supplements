import Witness

/-! Exact spectral formulation and comparison with Li–Wang, §2 and §3.
The only remaining witness constraint is a quartic inequality on two complex
three-vectors. The conjugations and all unitary quantifiers are retained. -/
noncomputable section
open Matrix
namespace Qutrit

theorem birkhoff_lower {x w : Spec} (hx : Antitone x) (hw : Monotone w)
    {M : Matrix (Fin 9) (Fin 9) ℝ} (hm : M ∈ doublyStochastic ℝ (Fin 9)) :
    (∑ i, x i * w i) ≤ ∑ i, x i * ∑ k, w k * M i k := by
  obtain ⟨a,ha,hs,he⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hm
  have hc (i : Fin 9) : (∑ k, w k * M i k) = ∑ σ, a σ * w (σ i) := by
    rw [← he]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    simp [Equiv.toPEquiv_apply, mul_comm]
  calc
    _ = ∑ σ, a σ * (∑ i, x i * w i) := by rw [← Finset.sum_mul, hs, one_mul]
    _ ≤ ∑ σ, a σ * (∑ i, x i * w (σ i)) :=
      Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
        ((hx.antivary hw).sum_mul_le_sum_mul_comp_perm (σ := σ)) (ha σ)
    _ = _ := by
      simp_rw [hc, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem spectral_lower {V U : Frame} (hv : Unitary V) (hu : Unitary U) {x w : Spec}
    (hx : Antitone x) (hw : Monotone w) :
    (∑ i, x i * w i) ≤ pairing (orbit V w) (orbit U x) := by
  rw [eval_orbit]
  simp only [prices, spectral_price, overlap_matrix]
  exact birkhoff_lower hx hw (doubly hv hu)

theorem spectral_equal {V : Frame} (hv : Unitary V) (x w : Spec) :
    pairing (orbit V w) (orbit V x) = ∑ i, x i * w i := by
  rw [eval_orbit, exact_prices hv]

def Block (V : Frame) (w : Spec) : Prop :=
  ∀ a b : LocalVec, 0 ≤ ∑ k, w k * Complex.normSq (overlap (V.col k) (productVec a b))

theorem block_iff (V : Frame) (w : Spec) :
    Block V w ↔ PositiveOnProducts (pairing (orbit V w)) := by
  simp only [PositiveOnProducts, spectral_price, Block]

theorem spectral_bad {x : Spec} (hx : Feasible x) (hbad : ¬ ASep x) :
    ∃ (V : Frame) (w : Spec), Unitary V ∧ Monotone w ∧ (∑ i, w i) = 1 ∧
      Block V w ∧ (∑ i, x i * w i) < 0 := by
  obtain ⟨F,U,hf,h1,hu,_,hn⟩ := dual_bad hx hbad
  obtain ⟨V,w,hv,hw,he⟩ := decompose (witness_hermitian F)
  have hprice (T : Frame) : prices (pairing (orbit V w)) T = prices F T := by
    rw [← he, witness_diag]
  have hsum := total_prices hv h1
  rw [← hprice V, exact_prices hv] at hsum
  refine ⟨V, w, hv, hw, hsum, ?_, ?_⟩
  · apply (block_iff V w).mpr
    intro a b
    rw [← he, herm_repr F (outer_hermitian _)]
    exact hf a b
  · have hl := spectral_lower hv hu hx.1 hw
    rw [eval_orbit, hprice U] at hl
    exact hl.trans_lt hn

theorem returns_bad {x w : Spec} {V : Frame} (hv : Unitary V)
    (hb : Block V w) (hn : (∑ i, x i * w i) < 0) : ¬ Sep (orbit V x) := by
  intro hs
  have hp := hs.evaluate ((block_iff V w).mp hb)
  rw [spectral_equal hv] at hp
  exact hn.not_ge hp

theorem spectral_iff {x : Spec} (hx : Feasible x) :
    ASep x ↔ ∀ (V : Frame) (w : Spec), Unitary V → Monotone w → (∑ i, w i) = 1 →
      Block V w → 0 ≤ ∑ i, x i * w i := by
  constructor
  · intro h V w hv _ _ hb
    exact le_of_not_gt fun hneg => returns_bad hv hb hneg (h V hv)
  · intro h
    by_contra hn
    obtain ⟨V,w,hv,hw,h1,hb,hneg⟩ := spectral_bad hx hn
    exact hneg.not_ge (h V w hv hw h1 hb)

theorem spectral_eight :
    Problem ↔ ∀ x : Spec, Feasible x → Eight x →
      ∀ (V : Frame) (w : Spec), Unitary V → Monotone w → (∑ i, w i) = 1 →
      Block V w → 0 ≤ ∑ i, x i * w i := by
  rw [eight]
  exact ⟨fun h x hx he => (spectral_iff hx).mp (h x hx he),
    fun h x hx he => (spectral_iff hx).mpr (h x hx he)⟩

theorem spectral_residual :
    Problem ↔ ∀ x : Spec, Feasible x → Residual x →
      ∀ (V : Frame) (w : Spec), Unitary V → Monotone w → (∑ i, w i) = 1 →
      Block V w → 0 ≤ ∑ i, x i * w i := by
  rw [residual_iff]
  exact ⟨fun h x hx hr => (spectral_iff hx).mp (h x hx hr),
    fun h x hx hr => (spectral_iff hx).mpr (h x hx hr)⟩

#check spectral_eight
#print axioms spectral_lower
#print axioms spectral_bad
#print axioms returns_bad
#print axioms spectral_eight
#print axioms spectral_residual
end Qutrit
