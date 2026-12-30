import Coupled

/-! Comparing a cell and the global sum in the same right coordinates. -/
noncomputable section
namespace Clone2
open Matrix
open scoped ComplexOrder MatrixOrder
variable {H : Type} [Fintype H] [DecidableEq H]

def Touched (Z : Hubs H) (x : Cell) (q : ℝ) (D : Op H) :=
  ∀ W : Op H, localGain Z x q (W * Wᴴ) ≤ localGain Z x q (D * Dᴴ)

theorem best_response {D Y : Op H} {Z : Hubs H} {x : Cell} {q : ℝ} (hq : 0 < q)
    (hm : Touched Z x q D) (he : pairing D Y = returnAt Z x (D * Dᴴ))
    (hb : ∀ W : Op H, pairing W Y ≤ returnAt Z x (W * Wᴴ)) : Y = q • D := by
  apply variational_rigid D Y hq
  intro W
  rw [he]
  exact (sub_le_sub (mul_le_mul_of_nonneg_left (hb W) (by norm_num : (0:ℝ) ≤ 2)) le_rfl).trans (hm W)

theorem response_energy {D Y : Op H} {Z : Hubs H} {x : Cell} {q : ℝ} (hq : 0 < q)
    (hm : Touched Z x q D) (he : pairing D (q • D) = returnAt Z x (D * Dᴴ))
    (hb : ∀ W : Op H, pairing W Y ≤ returnAt Z x (W * Wᴴ)) :
    mass Y ≤ mass (q • D) := by
  have hl := hm (q⁻¹ • Y)
  unfold localGain at hl
  rw [← he] at hl
  have ho := hb (q⁻¹ • Y)
  have h : 2 * pairing (q⁻¹ • Y) Y - q * mass (q⁻¹ • Y) ≤
      2 * pairing D (q • D) - q * mass D :=
    (sub_le_sub (mul_le_mul_of_nonneg_left ho (by norm_num : (0:ℝ) ≤ 2)) le_rfl).trans hl
  rw [pairing_symm, scale_pair, pairing_self, scale_mass, scale_pair, pairing_self] at h
  have h' := mul_le_mul_of_nonneg_left h hq.le
  have hd : q * (2 * (q⁻¹ * mass Y) - q * (q⁻¹ ^ 2 * mass Y)) = mass Y := by
    field_simp
    ring
  rw [hd] at h'
  rw [scale_mass]
  linarith only [h']

theorem cell_change {D B : Op H} {Z : Hubs H} {x : Cell} {q : ℝ} (hq : 0 < q)
    (hm : Touched Z x q D) (hg : B * Bᴴ = Z.sums.whole * Z.sums.wholeᴴ)
    (he : pairing D B = fidelity 1 Z.sums.whole (D * Dᴴ))
    (B' : Op H) (hg' : B' * B'ᴴ = Z.sums.whole * Z.sums.wholeᴴ) :
    mass (q • D + (1/16 : ℝ) • (B' - B)) ≤ mass (q • D) := by
  obtain ⟨a, ha, _, ga⟩ := edge_max D (Z.single x)
  obtain ⟨c, hc, _, gc⟩ := edge_max D (Z.sums.row x.1)
  obtain ⟨d, hd, _, gd⟩ := edge_max D (Z.sums.col x.2)
  let F := fun b : Op H => a + (1/16 : ℝ) • b + (1/4 : ℝ) • c + (1/4 : ℝ) • d
  have hmj (b : Op H) (h : b * bᴴ = Z.sums.whole * Z.sums.wholeᴴ) (W : Op H) :
      pairing W (F b) ≤ returnAt Z x (W * Wᴴ) := by
    dsimp only [F]
    rw [combine, returnAt]
    exact add_le_add (add_le_add (add_le_add (edge_le W _ _ ha)
      (div_le_div_of_nonneg_right (edge_le W _ _ h) (by norm_num)))
      (div_le_div_of_nonneg_right (edge_le W _ _ hc) (by norm_num)))
      (div_le_div_of_nonneg_right (edge_le W _ _ hd) (by norm_num))
  have h0 : pairing D (F B) = returnAt Z x (D * Dᴴ) := by
    dsimp only [F]
    rw [combine, ga, he, gc, gd]
    rfl
  have eq := best_response hq hm h0 (hmj B hg)
  have hh := response_energy hq hm (show pairing D (q • D) = _ by rw [← eq]; exact h0)
    (hmj B' hg')
  have ht : q • D + (1/16 : ℝ) • (B' - B) = F B' := by
    rw [← eq, smul_sub]
    dsimp only [F]
    abel
  rwa [ht]

structure Stable (R : Cell → Op H) (Z : Hubs H) : Prop extends Coupled R Z where
  strict : 0 < quadratic Z
  env : ∀ S : Cell → Op H, (∀ x, (S x).PosSemidef) → payoff S Z ≤ quadratic Z * weight S
  globalMax : ∀ X : Cell → Op H, marg X = R → mass (∑ x, X x) ≤ mass Z.sums.whole

theorem stable_upgrade (T : Tests H) (ht : T.valid) (X₀ : Cell → Op H) (U₀ : Rotations H)
    (h₀ : energy X₀ = 1) (hp : 0 < score T X₀ U₀) :
    ∃ (R : Cell → Op H) (Z : Hubs H), Stable R Z ∧ score T X₀ U₀ ≤ quadratic Z := by
  obtain ⟨X,U,hx,hm⟩ := max_square T X₀ h₀
  obtain ⟨Z,hz,fit,e,hq⟩ := critical_supported T ht X U
  have hi := (hm X₀ U₀ h₀).trans hq
  have hr (x) : (marg X x).PosSemidef := posSemidef_self_mul_conjTranspose _
  have hw : weight (marg X) = 1 := hx
  have henv := fits_bound T ht Z fit (quadratic Z) (fun Y V hy => (hm Y V hy).trans hq)
  have he : payoff (marg X) Z = quadratic Z * weight (marg X) := by rw [hw,mul_one,payoff_eq e]
  refine ⟨marg X,Z,⟨⟨hr,hw,hz,e,simultaneous_cells (marg X) Z hr (hp.trans_le hi) he henv⟩,
    hp.trans_le hi,henv,?_⟩,hi⟩
  intro Y hy
  obtain ⟨A,_,ha⟩ := upper_list (1 : Op H) Y
  have ha' : mass (∑ x, Y x) ≤ benefit 1 A (marg X) := by
    rw [← hy]
    simp only [Matrix.one_mul] at ha
    exact ha
  let Z' : Hubs H := ⟨Z.single,⟨A,Z.sums.row,Z.sums.col⟩⟩
  have hf : Fits T Z' := ⟨fit.single,fit.row,fit.col⟩
  have hb := fits_bound T ht Z' hf (quadratic Z) (fun W V h => (hm W V h).trans hq) _ hr
  rw [← he] at hb
  simp only [payoff,Z',balanced_value _ _ e.whole] at hb
  linarith only [ha',hb]

theorem Stable.touched {R : Cell → Op H} {Z : Hubs H} (s : Stable R Z) (x : Cell)
    (D : Op H) (hd : D * Dᴴ = R x) : Touched Z x (quadratic Z) D := by
  classical
  intro W
  rw [hd]
  let S := Function.update R x (W * Wᴴ)
  have hs (i) : (S i).PosSemidef := by
    by_cases hi : i = x
    · subst i
      simpa [S] using posSemidef_self_mul_conjTranspose W
    · simpa [S,hi] using s.positive i
  have hh : (∑ i, localGain Z i (quadratic Z) (S i)) ≤ ∑ i, localGain Z i (quadratic Z) (R i) := by
    rw [local_sum, local_sum, payoff_eq s.hubs, s.normalized, mul_one, sub_self, zero_add]
    linarith only [s.env S hs]
  have hz : (∑ i ∈ Finset.univ.erase x, localGain Z i (quadratic Z) (S i)) =
      ∑ i ∈ Finset.univ.erase x, localGain Z i (quadratic Z) (R i) :=
    Finset.sum_congr rfl fun i hi => by simp only [S, Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    ← Finset.add_sum_erase Finset.univ (fun i => localGain Z i (quadratic Z) (R i))
      (Finset.mem_univ x), hz, add_le_add_iff_right] at hh
  simpa [S] using hh

structure Common (R : Cell → Op H) (Z : Hubs H) (X : Cell → Op H) : Prop where
  gram : marg X = R
  aligned : ∀ x, Z.sums.wholeᴴ * X x = root (Z.sums.wholeᴴ * R x * Z.sums.whole)
  total : ∑ x, X x = Z.sums.whole

theorem common_frame {R : Cell → Op H} {Z : Hubs H} (s : Stable R Z) :
    ∃ X : Cell → Op H, Common R Z X := by
  let B := Z.sums.whole
  choose U hu he using fun x => square_alignment 1 B (root (R x))
  let X := fun x => root (R x) * U x
  have hg : marg X = R := funext fun x => (marg_right _ _ (hu x)).trans (root_gram (s.positive x))
  have hal (x) : Bᴴ * X x = root (Bᴴ * R x * B) := by
    simpa only [X, Matrix.mul_one, conjTranspose_conjTranspose, root_gram (s.positive x)] using he x
  refine ⟨X,hg,hal,?_⟩
  apply Eq.symm
  refine tangent_rigid B (∑ x, X x) (s.globalMax X hg) ?_
  have wh : (∑ i, root (Bᴴ * R i * B)) = Bᴴ * B := s.hubs.whole
  rw [← pairing_self, pairing, pairing, Matrix.mul_sum]
  simp only [hal,wh,le_refl]

end Clone2
