import JointCompact
import RayOrder

/-! A two-inequality lift of the joint cut. It is stable under congruence.
This replaces differentiation of the spectral absolute value at zero. -/
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
namespace Qutrit.Joint
open Wick

theorem block_of_orbit {V : Frame} {w : Spec} (h : BlockPositive (orbit V w)) :
    Block V w := by
  apply (block_iff _ _).mpr
  intro a b
  change 0 ≤ (orbit V w * vecMulVec (ket a b) (star (ket a b))).trace.re
  rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  exact h.2 a b

theorem total_nn {V : Frame} {w : Spec} (hv : Unitary V) (hb : Block V w) :
    0 ≤ total w := by
  have h1 : Sep 1 := by
    rw [← basis_sum]
    exact Sep.sum _ fun i => sep_hull (subset_convexHull ℝ atoms (basis_mem i))
  have ht : 0 ≤ tr (orbit V w * 1) := h1.evaluate ((block_iff _ _).mp hb)
  rwa [Matrix.mul_one,trace_orbit hv] at ht

theorem block_scale {V : Frame} {w : Spec} (hb : Block V w) {c : ℝ} (hc : 0 ≤ c) :
    Block V (c • w) := by
  intro a b
  simpa only [Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum] using
    mul_nonneg hc (hb a b)

theorem scale_price (x w : Spec) (c : ℝ) : price x (c • w) = c * price x w := by
  simp only [price,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem cut_scale (w : Spec) (s : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    cut s (r • w) = r • cut s w := by
  funext i
  simp only [cut,Pi.smul_apply,smul_eq_mul]
  rw [mul_left_comm (1-s),mul_max_of_nonneg _ _ hr]

theorem Universal.unnormalized {s : ℝ} (h : Universal s)
    {V : Frame} {w : Spec} (hv : Unitary V) (ho : Monotone w) (hb : Block V w) :
    Supports (cut s w) := by
  rcases (total_nn hv hb).eq_or_lt with hz|hp
  · have hw : w = 0 := by
      have hp' : squareSum w ≤ (total w)^2 := witness_purity hv hb
      rw [← hz] at hp'
      funext i
      have hi : w i ^ 2 ≤ squareSum w := Finset.single_le_sum (f:=fun j => w j^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      change w i = 0
      nlinarith
    intro x _
    simp [hw,cut,price]
  have hi := inv_pos.mpr hp
  have hn : Witness V ((total w)⁻¹ • w) :=
    ⟨hv,fun _ _ hle => mul_le_mul_of_nonneg_left (ho hle) hi.le,
      by rw [total_scale,inv_mul_cancel₀ hp.ne'],block_scale hb hi.le⟩
  intro x hx
  have he := h _ _ hn x hx
  rw [cut_scale _ _ hi.le,scale_price] at he
  exact nonneg_of_mul_nonneg_right he hi

def MatrixSupport (Y : Op) : Prop :=
  ∀ (x : Spec), Feasible x → ∀ U : Frame, Unitary U → 0 ≤ pairing Y (orbit U x)

def Lift (s : ℝ) (W Y : Op) : Prop :=
  BlockPositive W ∧ Y.IsHermitian ∧ (Y-W).PosSemidef ∧
    (Y-(1-s) • W).PosSemidef

theorem lift_of_cut {V : Frame} {w : Spec} (hb : Block V w) (s : ℝ) :
    Lift s (orbit V w) (orbit V (cut s w)) := by
  have hp {u : Spec} (hu : ∀ i, u i ≤ cut s w i) :
      (orbit V (cut s w) - orbit V u).PosSemidef := by
    rw [expansion,expansion,← Finset.sum_sub_distrib]
    apply posSemidef_sum
    intro i _
    rw [← sub_smul]
    exact (posSemidef_vecMulVec_self_star _).smul (sub_nonneg.mpr (hu i))
  refine ⟨orbit_positive hb,orbit_herm ..,hp (fun _ => le_max_left ..),?_⟩
  rw [← orbit_scale]
  exact hp fun _ => le_max_right ..

theorem Universal.support_lift {s : ℝ} (h : Universal s) (ht : s ≤ 1)
    {W Y : Op} (hl : Lift s W Y) : MatrixSupport Y := by
  obtain ⟨hw,hy,h1,h2⟩ := hl
  obtain ⟨V,w,hv,ho,rfl⟩ := decompose hw.1
  obtain ⟨U,u,hu,hm,rfl⟩ := decompose hy
  have hs := h.unnormalized hv ho (block_of_orbit hw)
  rw [← orbit_scale] at h2
  have hle (i : Fin 9) : cut s w i ≤ u i := max_le
    (order_roots hv ho hu hm h1 i)
    (order_roots hv (show Monotone ((1-s) • w) from fun _ _ hi =>
      mul_le_mul_of_nonneg_left (ho hi) (sub_nonneg.mpr ht)) hu hm h2 i)
  intro x hx A ha
  apply le_trans _ (spectral_lower hu ha hx.1 hm)
  apply le_trans (hs _ hx)
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle i) (hx.2.1 i)

theorem lift_iff {s : ℝ} (ht : s ≤ 1) :
    Universal s ↔ ∀ W Y, Lift s W Y → MatrixSupport Y := by
  refine ⟨fun h _ _ => h.support_lift ht,?_⟩
  intro h V w hw x hx
  have hp := h _ _ (lift_of_cut hw.2.2.2 s) x hx V hw.1
  rwa [spectral_equal hw.1] at hp

#print axioms Universal.unnormalized
#print axioms Universal.support_lift
#print axioms lift_iff
end Qutrit.Joint
