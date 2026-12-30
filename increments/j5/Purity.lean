import Slices

/-! A sum-of-squares filter on the spectral tests, including the entire
two-qutrit Gurvits–Barnum ball. No numerical purity oracle is used. -/
noncomputable section
namespace Qutrit

def squareSum (x : Spec) : ℝ := ∑ i, x i ^ 2
def price (x w : Spec) : ℝ := ∑ i, x i * w i
def total (x : Spec) : ℝ := ∑ i, x i

def distanceSq (x w : Spec) : ℝ :=
  ∑ i, (total x * w i + 8 * x i - total x)^2

theorem slack_identity (x w : Spec) (h1 : total w = 1) :
    distanceSq x w + (total x)^2 * (1 - squareSum w) =
    8 * (8 * squareSum x - (total x)^2) + 16 * total x * price x w := by
  have he (i : Fin 9) :
      (total x * w i + 8*x i - total x)^2 =
      (total x)^2 * (w i)^2 + 64 * (x i)^2 + (total x)^2 +
      (16 * total x) * (x i*w i) - (2 * (total x)^2) * w i - (16 * total x) * x i := by
    ring
  unfold distanceSq
  simp_rw [he]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold price squareSum
  unfold total at *
  rw [h1]
  norm_num
  ring

theorem negative_local {x w : Spec} (hx : 0 ≤ total x) (h1 : total w = 1)
    (hneg : price x w < 0) (hp : squareSum w ≤ 1) (hpos : total x ≠ 0) :
    (total x)^2 < 8 * squareSum x ∧
    distanceSq x w + (total x)^2 * (1 - squareSum w) <
      8 * (8 * squareSum x - (total x)^2) := by
  have hn : 16 * total x * price x w < 0 := mul_neg_of_pos_of_neg
    (mul_pos (by norm_num) (hx.lt_of_ne hpos.symm)) hneg
  have hlt := (slack_identity x w h1).trans_lt (add_lt_of_neg_right _ hn)
  have hd : 0 ≤ distanceSq x w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨by linarith [mul_nonneg (sq_nonneg (total x)) (sub_nonneg.mpr hp)], hlt⟩

theorem negative_total {x w : Spec} (hx : Feasible x) (hn : price x w < 0) : 0 < total x := by
  by_cases hz : x = 0
  · simp [price, hz] at hn
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  exact Finset.sum_pos' (fun i _ => hx.2.1 i)
    ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hx.2.1 i) (Ne.symm hi)⟩

theorem unit_purity {w : Spec} {V : Frame} (hv : Unitary V)
    (h1 : total w = 1) (hb : Block V w) : squareSum w ≤ 1 := by
  have hh := witness_purity hv hb
  unfold total at h1
  rwa [h1, one_pow] at hh

theorem ball {x : Spec} (hx : Feasible x) (hc : 8 * squareSum x ≤ (total x)^2) :
    ASep x := by
  by_contra hn
  obtain ⟨V,w,hv,_,h1,hb,hneg⟩ := spectral_bad hx hn
  have ht := negative_total hx hneg
  exact hc.not_gt (negative_local ht.le h1 hneg (unit_purity hv h1 hb) ht.ne').1

/-- The support inequality of Li–Wang (lower purity bound) in a form that includes the case
of a vanishing projected denominator. The comparison vector and the tested
linear constraint are explicit parameters. -/
theorem tangent (w ν g : Spec) (F t : ℝ) (ht : 0 ≤ t)
    (hν : squareSum ν = 1) (hF : F ≤ price w ν) :
    2 * price w g - 2*t * price g ν - squareSum g - (t-F)^2 ≤ squareSum w - F^2 := by
  have hn : 0 ≤ ∑ i, (w i - t * ν i - g i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he (i : Fin 9) : (w i - t * ν i - g i)^2 =
      w i ^ 2 + t^2 * ν i ^ 2 + g i ^ 2 - (2*t)*(w i * ν i) -
      2*(w i*g i) + (2*t)*(g i*ν i) := by ring
  simp_rw [he] at hn
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hn
  unfold price squareSum at *
  rw [hν] at hn
  linarith [mul_le_mul_of_nonneg_left hF ht]

def HardPair (x w : Spec) : Prop :=
  (total x)^2 < 8 * squareSum x ∧ squareSum w ≤ 1 ∧
  (total x)^2 * (1 - squareSum w) < 8 * (8 * squareSum x - (total x)^2) ∧
  (∀ i, (total x * w i + 8*x i - total x)^2 < 8 * (8 * squareSum x - (total x)^2))

theorem hard_pair_iff :
    Problem ↔ ∀ x : Spec, Feasible x → Residual x →
      ∀ (V : Frame) (w : Spec), Unitary V → Monotone w → total w = 1 →
      Block V w → HardPair x w → 0 ≤ price x w := by
  refine ⟨fun h x hx hr V w hv hw h1 hb _ =>
    spectral_residual.mp h x hx hr V w hv hw h1 hb, fun h => spectral_residual.mpr ?_⟩
  intro x hx hr V w hv hw h1 hb
  by_contra! hn
  have ht := negative_total hx hn
  have hp := unit_purity hv h1 hb
  obtain ⟨hball,hsl⟩ := negative_local ht.le h1 hn hp ht.ne'
  have hd : 0 ≤ distanceSq x w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ht' := mul_nonneg (sq_nonneg (total x)) (sub_nonneg.mpr hp)
  refine hn.not_ge (h x hx hr V w hv hw h1 hb ⟨hball,hp,by linarith,fun i => ?_⟩)
  have hi : (total x * w i + 8*x i - total x)^2 ≤ distanceSq x w :=
    Finset.single_le_sum (f := fun j => (total x * w j + 8*x j - total x)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  linarith

#print axioms ball
#print axioms tangent
#print axioms hard_pair_iff
end Qutrit
