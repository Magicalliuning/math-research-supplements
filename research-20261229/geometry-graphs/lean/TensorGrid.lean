import TensorRound
import Quadrature

/-! Exact balanced words on a single grid centred at the mean. A finite alphabet may
be any superset of the active nodes. In particular testing needs no decisions at the
boundary of the body, and unused sites carry zero integrated basis mass. -/

open MeasureTheory Set
open OMA.S_finance_convex_body_complete_mixability

namespace LatticeMix
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def loc {d} (k : ℕ) (c x : E d) : Point d := fun j => (k : ℝ) * (x j - c j)

def Close {d} (k : ℕ) (c x : E d) (z : Site d) : Prop :=
  ∀ j, |loc k c x j - (z j : ℝ)| < 1

def Active {d} (k : ℕ) (c : E d) (K : Set (E d)) : Set (Site d) :=
  {z | ∃ x ∈ K, Close k c x z}

theorem active_finite {d} (k : ℕ) (c : E d) {K : Set (E d)} (hc : IsCompact K) :
    (Active k c K).Finite := by
  classical
  rcases K.eq_empty_or_nonempty with h | h
  · simp [Active,h]
  have hb (j : Fin d) : ∃ R : Set ℤ, R.Finite ∧
      ∀ z ∈ Active k c K, z j ∈ R := by
    let f (x : E d) := loc k c x j
    have hF : Continuous f :=
      continuous_const.mul ((EuclideanSpace.proj j).continuous.sub continuous_const)
    obtain ⟨u,_,hu⟩ := hc.exists_isMinOn h hF.continuousOn
    obtain ⟨v,_,hv⟩ := hc.exists_isMaxOn h hF.continuousOn
    refine ⟨Icc ⌊f u - 1⌋ ⌈f v + 1⌉,Set.finite_Icc _ _,?_⟩
    rintro z ⟨x,hx,hz⟩
    have ht : |f x - z j| < 1 := hz j
    have h₁ : f u ≤ f x := hu hx
    have h₂ : f x ≤ f v := hv hx
    constructor
    · have he : (⌊f u - 1⌋ : ℝ) ≤ z j := by
        linarith [(abs_lt.mp ht).2,Int.floor_le (f u-1)]
      exact_mod_cast he
    · have he : (z j : ℝ) ≤ ⌈f v + 1⌉ := by
        linarith [(abs_lt.mp ht).1,Int.le_ceil (f v+1)]
      exact_mod_cast he
  choose R hf hm using hb
  have hi (j : Fin d) : Finite (R j) := hf j
  let p : ((j : Fin d) → R j) → Site d := fun v j => v j
  apply (Set.finite_range p).subset
  intro z hz
  exact ⟨fun j => ⟨_,hm j z hz⟩,rfl⟩

noncomputable def testCost {d} (k : ℕ) (c : E d) (S : Finset (Site d))
    (a : Site d → ℤ) (x : E d) := tensor S a (loc k c x)

theorem test_continuous {d} (k : ℕ) (c : E d) (S : Finset (Site d))
    (a : Site d → ℤ) : Continuous (testCost k c S a) := by
  unfold testCost tensor
  apply continuous_finsetSum
  intro z _
  apply continuous_const.mul
  unfold basis
  apply continuous_finsetProd
  intro j _
  unfold hat
  exact (continuous_const.sub
    (((continuous_const.mul ((EuclideanSpace.proj j).continuous.sub continuous_const)).sub
      continuous_const).abs)).max continuous_const

def Admits {d} (n : ℕ) (K : Set (E d)) (ν : Measure (E d)) (k : ℕ) : Prop :=
  ∀ (S : Finset (Site d)), Active k (∫ x, x ∂ν) K ⊆ (S : Set (Site d)) →
    ∀ a : Site d → ℤ, ∃ z : Fin n → Site d,
      (∀ i, z i ∈ S) ∧ (∀ j, ∑ i, z i j = 0) ∧
      (∑ i, (a (z i) : ℝ)) ≤ (n : ℝ) * ∫ x, testCost k (∫ y, y ∂ν) S a x ∂ν

theorem admits_of_mix {d n : ℕ} (hn : 0 < n) {K : Set (E d)} (hK : IsConvexBody K)
    (hm : CompletelyMixable n (uniformOn K)) (k : ℕ) : Admits n K (uniformOn K) k := by
  intro S hS a
  let c := ∫ y, y ∂uniformOn K
  obtain ⟨x,hx,hs,hcost⟩ := (body_quadrature_iff hn hK).mp hm
    (testCost k c S a) (test_continuous ..)
  have hs' (j : Fin d) : ∑ i, loc k c (x i) j = 0 := by
    have h₁ : ∑ i, x i j = (n : ℝ) * c j := by
      have h₂ := congrArg (EuclideanSpace.proj j) hs
      rw [map_sum,map_nsmul,nsmul_eq_mul] at h₂
      exact h₂
    simp only [loc,← Finset.mul_sum,Finset.sum_sub_distrib,h₁,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,sub_self,mul_zero]
  obtain ⟨z,hz,ha,hb⟩ := round_matrix (fun i => loc k c (x i))
    (fun _ => tensor S a) hs' (fun _ => tensor_linear S a)
  have hmem (i) : z i ∈ S := hS ⟨x i,hx i,ha i⟩
  refine ⟨z,hmem,hz,?_⟩
  rw [← hcost]
  exact (le_of_eq (Finset.sum_congr rfl fun i _ => (tensor_node S a (hmem i)).symm)).trans hb

theorem nodes_near {d k : ℕ} {c x y : E d} {z : Site d} {δ : ℝ}
    (hk : 2 * Real.sqrt d < (k : ℝ) * δ)
    (hx : Close k c x z) (hy : Close k c y z) : dist x y < δ := by
  have hcoord (j : Fin d) : ‖((k : ℝ) • (x-y)).ofLp j‖ ^ 2 ≤ 4 := by
    have h₁ := abs_lt.mp (hx j)
    have h₂ := abs_lt.mp (hy j)
    unfold loc at h₁ h₂
    change ‖(k : ℝ) * (x j - y j)‖ ^ 2 ≤ 4
    rw [Real.norm_eq_abs,sq_abs]
    nlinarith [mul_nonneg
      (show 0 ≤ 2-((k : ℝ)*(x j-y j)) by linarith)
      (show 0 ≤ 2+((k : ℝ)*(x j-y j)) by linarith)]
  have hb : ‖(k : ℝ) • (x-y)‖ ^ 2 ≤ (d : ℝ) * 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => hcoord j)
  have hc : ‖(k : ℝ) • (x-y)‖ ≤ 2 * Real.sqrt d := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (d : ℝ) by positivity),
      Real.sqrt_nonneg (d : ℝ),norm_nonneg ((k : ℝ) • (x-y))]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ))] at hc
  rw [dist_eq_norm]
  by_contra! hh
  exact hk.not_ge ((mul_le_mul_of_nonneg_left hh (by positivity)).trans hc)

#print axioms active_finite
#print axioms admits_of_mix
#print axioms nodes_near

end LatticeMix
