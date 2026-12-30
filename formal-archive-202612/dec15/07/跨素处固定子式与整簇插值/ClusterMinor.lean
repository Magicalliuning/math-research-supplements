import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Lemmas
open Matrix Polynomial

namespace ClusterMinor

theorem moveJet {R : Type*} [CommRing R] (P : R[X]) (x y : R) (e s : ℕ)
    (h : P.natDegree ≤ s) :
    (hasseDeriv e P).eval x =
    ∑ i ∈ Finset.range (s-e+1), ((i+e).choose e : R) *
      (hasseDeriv (i+e) P).eval y * (x-y)^i := by
  have hd : (hasseDeriv e (taylor y P)).natDegree < s-e+1 := by
    refine Nat.lt_succ_of_le ((natDegree_hasseDeriv_le _ _).trans ?_)
    rw [natDegree_taylor]
    exact Nat.sub_le_sub_right h e
  have t : (hasseDeriv e P).eval x =
      (hasseDeriv e (taylor y P)).eval (x-y) := by
    rw [← taylor_coeff, ← taylor_coeff, taylor_taylor, sub_add_cancel]
  rw [t, eval_eq_sum_range' hd]
  simp only [hasseDeriv_coeff,taylor_coeff]

theorem replacePower {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [CommRing R] (M : Matrix ι ι R) (Z : κ → ι → R)
    (x : ι → R) (a : κ → R) (N : ι → ℕ) (D : κ → ℕ)
    (h : ∀ i, (∑ k, (x k ^ N k) • M i k) + (∑ l, (a l ^ D l) • Z l i) = 0)
    (j : ι) :
    x j ^ N j * M.det + (∑ l, a l ^ D l * (M.updateCol j (Z l)).det) = 0 := by
  let L : (ι → R) →+ R := {
    toFun := fun u => (M.updateCol j u).det
    map_zero' := Matrix.det_eq_zero_of_column_eq_zero j (by intros; simp)
    map_add' := fun u v => M.det_updateCol_add j u v }
  have h0 : (fun i => ∑ k, (x k ^ N k) • M i k) +
      (∑ l, (a l ^ D l) • Z l) = 0 := by
    funext i
    simpa only [Pi.add_apply, Finset.sum_apply,Pi.smul_apply, Pi.zero_apply] using h i
  have h1 := congrArg L h0
  rw [map_add, map_sum, map_zero] at h1
  change (M.updateCol j (fun i => ∑ k, (x k ^ N k) • M i k)).det +
      (∑ l, (M.updateCol j (a l ^ D l • Z l)).det) = 0 at h1
  rw [M.det_updateCol_sum j (fun k => x k ^ N k)] at h1
  simpa only [smul_eq_mul, det_updateCol_smul] using h1

theorem treeSum {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ι)
    (d a : ι → ℚ) :
    (∑ i, d i * (a i - ∑ j with p j = i, a j)) =
      ∑ i, (d i - d (p i)) * a i := by
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  conv_rhs => rw [← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ) (t := Finset.univ) (g := p)
    (fun i _ => Finset.mem_univ _) (fun i => d (p i) * a i)]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl ?_)
  intro j hj
  rw [(Finset.mem_filter.mp hj).2]

theorem slotMinimum (S : Finset ℕ) (n : ℕ) (hn : S.card = n) :
    n * (n-1) ≤ (∑ i ∈ S, i) * 2 := by
  have hc : (Finset.range n \ S).card = (S \ Finset.range n).card :=
    Finset.card_sdiff_comm ((Finset.card_range _).trans hn.symm)
  have ht : (∑ i ∈ Finset.range n \ S, i) ≤ ∑ i ∈ S \ Finset.range n, i :=
    calc
      _ ≤ ∑ _i ∈ Finset.range n \ S, n :=
        Finset.sum_le_sum (fun i hi => (Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1).le)
      _ = ∑ _i ∈ S \ Finset.range n, n := by rw [Finset.sum_const,Finset.sum_const,hc]
      _ ≤ _ := Finset.sum_le_sum (fun i hi => Nat.le_of_not_gt
        (fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_range.mpr h)))
  have ht' := Nat.add_le_add_left ht (∑ i ∈ S ∩ Finset.range n, i)
  rw [Finset.sum_inter_add_sum_sdiff,Finset.inter_comm,
      Finset.sum_inter_add_sum_sdiff] at ht'
  rw [← Finset.sum_range_id_mul_two n]
  exact Nat.mul_le_mul_right _ ht'

theorem lowerCost (m r : ℕ) (hr : 0 < r) (S : Finset ℕ)
    (h : S.card = m + r) :
    m * (m+1) + 2*m*(r-1) + r*(r-1) ≤ (∑ i ∈ S, i) * 2 := by
  refine le_trans ?_ (slotMinimum S _ h)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [Nat.succ_sub_one, Nat.add_succ m t, Nat.succ_sub_one, Nat.succ_eq_add_one,Nat.succ_eq_add_one]
  exact le_of_eq (by ring)

theorem unboundedGain (r : ℚ) (hr : 2 ≤ r) :
    r / 2 * (r*r + r*(r-1)/2) ≤ r*r*(r-1) + r*(r-1)/2 := by
  have hp := mul_nonneg (show 0 ≤ r by linarith) (mul_nonneg
    (show 0 ≤ r-2 by linarith) (show 0 ≤ r+1 by linarith))
  linarith

theorem exchangeCost {ι : Type*} [DecidableEq ι] (J : Finset ι) (j : ι) (hj : j ∈ J)
    (c : ι → ℚ) (a b h : ℚ) (hc : c j ≤ h)
    (hu : a + ∑ i ∈ J.erase j, c i ≤ b) :
    a + (∑ i ∈ J, c i) - h ≤ b := by
  rw [Finset.sum_erase_eq_sub hj] at hu
  linarith

theorem scaleDegree (n g s f : ℕ) (hs : f ≤ s) (hg : s ≤ g) (hn : g ≤ n) :
    n - (g-s) - f + (g-s) = n-f := by omega

theorem combinePlaces {ι : Type*} (V : Finset ι) (w l h u t c : ι → ℚ)
    (d N : ℚ) (hw : ∀ i ∈ V, 0 ≤ w i)
    (hb : ∀ i ∈ V, l i ≤ d*h i - u i + c i)
    (hp : ∑ i ∈ V, w i * u i = 0) :
    N*((∑ i ∈ V, w i * h i) - ∑ i ∈ V, w i * t i) +
      (∑ i ∈ V, w i * (l i - N*(h i - t i))) ≤
    d*(∑ i ∈ V, w i * h i) + ∑ i ∈ V, w i * c i := by
  rw [← sub_zero (d*(∑ i ∈ V, w i * h i)), ← hp]
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i hi => ?_)
  linarith [mul_le_mul_of_nonneg_left (hb i hi) (hw i hi)]

end ClusterMinor
#print axioms ClusterMinor.moveJet
#print axioms ClusterMinor.replacePower
#print axioms ClusterMinor.treeSum
#print axioms ClusterMinor.slotMinimum
#print axioms ClusterMinor.lowerCost
#print axioms ClusterMinor.unboundedGain
#print axioms ClusterMinor.exchangeCost
#print axioms ClusterMinor.scaleDegree
#print axioms ClusterMinor.combinePlaces
