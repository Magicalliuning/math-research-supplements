import TensorGrid
import RationalPolytopes

/-! Bounded support and a cofinal sequence of integer alphabets suffice.
The analytic content of this file is independent of how the finite LP is solved. -/
open MeasureTheory Set
open OMA.S_finance_convex_body_complete_mixability
namespace LatticeMix

noncomputable def dev {d n : ℕ} (c : E d) (x : Fin n → E d) : ℝ :=
  ∑ j, |(∑ i, x i).ofLp j - (n • c).ofLp j|

theorem dev_le {d n k : ℕ} {c : E d} {x : Fin n → E d} {z : Fin n → Site d}
    (hx : ∀ i, Close k c (x i) (z i)) (hz : ∀ j, ∑ i, z i j = 0) :
    (k : ℝ) * dev c x ≤ (d : ℝ) * n := by
  have hj (j : Fin d) : (k : ℝ) * |(∑ i, x i).ofLp j - (n • c).ofLp j| ≤ n := by
    have hsum : (∑ i, x i).ofLp j = ∑ i, x i j := map_sum (EuclideanSpace.proj j) x _
    have hsm : (n • c).ofLp j = (n : ℝ) * c j := by
      change (EuclideanSpace.proj j) (n • c) = _
      rw [map_nsmul,nsmul_eq_mul]
      rfl
    have h₀ : (∑ i, (z i j : ℝ)) = 0 := by exact_mod_cast hz j
    have he : (∑ i, (loc k c (x i) j - (z i j : ℝ))) =
        (k : ℝ) * ((∑ i, x i).ofLp j - (n • c).ofLp j) := by
      simp only [loc,Finset.sum_sub_distrib,h₀,sub_zero,← Finset.mul_sum,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hsum,hsm]
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k), ← abs_mul, ← he]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hx i j).le)
  unfold dev
  rw [Finset.mul_sum]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hj j)

theorem approx {d n : ℕ} {K : Set (E d)} (hK : IsConvexBody K)
    (h : ∀ b : ℕ, ∃ k > b, Admits n K (uniformOn K) k)
    (f : BoundedContinuousFunction (E d) ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ x : Fin n → E d, (∀ i, x i ∈ K) ∧
      dev (∫ y, y ∂uniformOn K) x ≤ n * ε ∧
      ∑ i, f (x i) ≤ n * (∫ y, f y ∂uniformOn K) + 2*n*ε := by
  classical
  have hp := uniformOn_probability hK
  let c := ∫ y, y ∂uniformOn K
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.1.uniformContinuousOn_of_continuous f.continuous.continuousOn) ε he
  obtain ⟨b,hb⟩ := exists_nat_gt (max (2 * Real.sqrt d / δ) (((d : ℝ)+1)/ε))
  obtain ⟨k,hk,ht⟩ := h b
  have hkp : 0 < (k : ℝ) := by exact_mod_cast (Nat.zero_le b).trans_lt hk
  have hk' := hb.trans (show (b : ℝ) < (k : ℝ) by exact_mod_cast hk)
  have h₁ : 2 * Real.sqrt d < (k : ℝ) * δ :=
    (div_lt_iff₀ hδ).mp ((le_max_left _ _).trans_lt hk')
  have h₂ : (d : ℝ)+1 < (k : ℝ)*ε :=
    (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hk')
  let S := (active_finite k c hK.1).toFinset
  have hS (z) : z ∈ S ↔ z ∈ Active k c K := Set.Finite.mem_toFinset _
  have hs (z : Site d) : ∃ x : E d, z ∈ S → x ∈ K ∧ Close k c x z := by
    by_cases hz : z ∈ S
    · obtain ⟨x,hx,hxz⟩ := (hS z).mp hz
      exact ⟨x,fun _ => ⟨hx,hxz⟩⟩
    exact ⟨0,fun h' => (hz h').elim⟩
  choose p hpr using hs
  let a (z) := ⌊(k : ℝ)*f (p z)⌋
  let T := testCost k c S a
  have htbound : (∫ y, T y ∂uniformOn K) ≤
      (k : ℝ) * ((∫ y, f y ∂uniformOn K) + ε) := by
    have hi : Integrable T (uniformOn K) := by
      have hi : Integrable T ((uniformOn K).restrict K) :=
        ContinuousOn.integrableOn_compact hK.1 (test_continuous k c S a).continuousOn
      rwa [Measure.restrict_eq_self_of_ae_mem (uniformOn_ae hK.1)] at hi
    have hf := f.integrable (uniformOn K)
    have hle : ∀ᵐ x ∂uniformOn K, T x ≤ (k : ℝ) * (f x + ε) := by
      filter_upwards [uniformOn_ae hK.1] with x hx
      obtain ⟨z,hz,hw⟩ := local_upper (tensor_linear S a) (loc k c x)
      have hm : z ∈ S := (hS _).mpr ⟨x,hx,hz⟩
      obtain ⟨hp',hd⟩ := hpr _ hm
      have hclose := hu (p z) hp' x hx (nodes_near h₁ hd hz)
      rw [Real.dist_eq] at hclose
      rw [tensor_node S a hm] at hw
      exact hw.trans ((Int.floor_le _).trans (mul_le_mul_of_nonneg_left
        (by linarith [(abs_lt.mp hclose).2]) hkp.le))
    have hm := integral_mono_ae hi ((hf.add (integrable_const ε)).const_mul (k : ℝ)) hle
    change (∫ y, T y ∂uniformOn K) ≤ ∫ y, (k : ℝ) * (f y + ε) ∂uniformOn K at hm
    simpa only [integral_const_mul,integral_add hf (integrable_const ε),
      integral_const,probReal_univ,one_smul] using hm
  obtain ⟨z,hm,hz,hw⟩ := ht S (fun z hz' => (hS _).mpr hz') a
  refine ⟨fun i => p (z i),fun i => (hpr _ (hm i)).1,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hkp
    refine (dev_le (c := c) (x := fun i => p (z i)) (z := z)
      (fun i => (hpr _ (hm i)).2) hz).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right (show (d : ℝ) ≤ k * ε by linarith)
      (Nat.cast_nonneg (α := ℝ) n)]
  · have hu' : ∑ i, (k : ℝ) * f (p (z i)) ≤ ∑ i, ((a (z i) : ℝ) + 1) :=
      Finset.sum_le_sum fun i _ => (Int.lt_floor_add_one _).le
    rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one] at hu'
    change ∑ i, (a (z i) : ℝ) ≤ (n : ℝ) * ∫ y, T y ∂uniformOn K at hw
    apply le_of_mul_le_mul_left _ hkp
    nlinarith [mul_le_mul_of_nonneg_left htbound (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ k*ε by linarith [Nat.cast_nonneg (α := ℝ) d])
        (Nat.cast_nonneg (α := ℝ) n)]

/-- No uniform rate of refinement is assumed. In particular every sufficiently
fine tensor test has a separator if this body does not admit a coupling. -/
theorem mix_iff_unbounded {d n : ℕ} (hn : 0 < n) {K : Set (E d)} (hK : IsConvexBody K) :
    CompletelyMixable n (uniformOn K) ↔ ∀ b : ℕ, ∃ k > b, Admits n K (uniformOn K) k := by
  constructor
  · exact fun h b => ⟨b+1,Nat.lt_succ_self _,admits_of_mix hn hK h _⟩
  intro h
  have hp := uniformOn_probability hK
  let c := ∫ y, y ∂uniformOn K
  apply mix_of_scalar hn hK.1 (uniformOn K) (n • c)
  intro f
  let B := (n : ℝ) * ∫ y, f y ∂uniformOn K
  let W : Set (Fin n → E d) := {x | ∀ i, x i ∈ K}
  have hw : IsCompact W := isCompact_pi_infinite (fun _ : Fin n => hK.1)
  obtain ⟨x₀,h₀,_⟩ := approx hK h f zero_lt_one
  let G (x : Fin n → E d) := max (dev c x) ((∑ i, f (x i)) - B)
  have hg : Continuous G := by
    apply Continuous.max
    · unfold dev
      apply continuous_finsetSum
      intro j _
      exact (((EuclideanSpace.proj j).continuous.comp
        (by fun_prop : Continuous (fun x : Fin n → E d => ∑ i, x i))).sub continuous_const).abs
    · exact (continuous_finsetSum _ (fun i _ => f.continuous.comp (continuous_apply i))).sub
        continuous_const
  obtain ⟨x,hx,hmin⟩ := hw.exists_isMinOn ⟨x₀,h₀⟩ hg.continuousOn
  have hG : G x ≤ 0 := by
    by_contra! hpos
    let ε := G x / (4*(n : ℝ))
    have he : 0 < ε := div_pos hpos (by positivity)
    obtain ⟨y,hy,hdev,hcost⟩ := approx hK h f he
    have heq : 4*(n : ℝ)*ε = G x :=
      mul_div_cancel₀ _ (show 4*(n : ℝ) ≠ 0 by positivity)
    have hy' : G y < G x := by
      change dev c y ≤ _ at hdev
      change (∑ i, f (y i)) ≤ B + _ at hcost
      exact max_lt (by linarith) (by linarith)
    exact hy'.not_ge (hmin hy)
  obtain ⟨hdev,hcost⟩ := max_le_iff.mp hG
  refine ⟨x,⟨hx,?_⟩,sub_nonpos.mp hcost⟩
  ext j
  have hle : |(∑ i, x i).ofLp j - (n • c).ofLp j| ≤ dev c x :=
    Finset.single_le_sum (f := fun t => |(∑ i, x i).ofLp t - (n • c).ofLp t|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (hle.trans hdev))

theorem mix_iff_every {d n : ℕ} (hn : 0 < n) {K : Set (E d)} (hK : IsConvexBody K) :
    CompletelyMixable n (uniformOn K) ↔ ∀ k : ℕ, 0 < k → Admits n K (uniformOn K) k := by
  refine ⟨fun h k _ => admits_of_mix hn hK h k,fun h => (mix_iff_unbounded hn hK).mpr ?_⟩
  exact fun b => ⟨b+1,Nat.lt_succ_self _,h _ (Nat.succ_pos _)⟩

#print axioms approx
#print axioms mix_iff_unbounded
#print axioms mix_iff_every

end LatticeMix
