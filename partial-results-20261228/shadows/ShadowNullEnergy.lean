import ShadowDisjoint

/-!
# Vanishing from the disjointness norm inequality

At order r=d+1 every signed vector with vanishing low moments is an
eigenvector for disjointness, with eigenvalue (-1)^r. The comparison
below discards the coordinates contributed by smaller complements.
-/

namespace VCShadow

open Finset

variable {α : Type*} [DecidableEq α] {Q : Finset α} {r d : ℕ}

def pairing {ι : Type*} [Fintype ι] (f g : ι → ℚ) : ℚ := ∑ i, f i * g i

theorem avoid_adjoint (f g : Q.powersetCard r → ℚ) :
    pairing (avoid f) g = pairing f (avoid g) := by
  unfold pairing avoid
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro X _
  refine sum_congr rfl ?_
  intro Y _
  by_cases h : Disjoint X.val Y.val
  · simp [h,h.symm]
  · simp [h, show ¬Disjoint Y.val X.val from fun h' => h h'.symm]

theorem moment_on_layer (f : Q.powersetCard r → ℚ) (T : Q.powersetCard r) :
    moment f T.val = f T := by
  unfold moment
  rw [sum_eq_single T]
  · simp
  · intro U _ hne
    exact if_neg fun h => hne (Subtype.ext
      (eq_of_subset_of_card_le h (by
        rw [(mem_powersetCard.mp U.property).2,(mem_powersetCard.mp T.property).2])).symm)
  · exact fun hn => (hn (mem_univ _)).elim

theorem avoid_null (f : Q.powersetCard (d+1) → ℚ)
    (hz : ∀ S : Finset α, S.card ≤ d → moment f S = 0) :
    avoid f = (-1 : ℚ)^(d+1) • f := by
  funext T
  have hc := (mem_powersetCard.mp T.property).2
  have he : avoid f T = cell f ∅ T.val := by simp [avoid,cell]
  rw [he,cell_formula f ∅ T.val (by simp) (by
    rw [empty_union]
    exact fun U _ hu => hz U (by omega)),empty_union,moment_on_layer, hc]
  rfl

theorem sqSum_diff {ι : Type*} [Fintype ι] (f g : ι → ℚ) (e : ℚ) (he : e * e = 1) :
    sqSum (f - e • g) = sqSum f + sqSum g - 2 * e * pairing g f := by
  unfold sqSum pairing
  rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro i _
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  calc
    _ = f i * f i + (e*e) * (g i * g i) - 2 * e * (g i * f i) := by ring
    _ = _ := by rw [he,one_mul]

theorem sqSum_nonneg {ι : Type*} [Fintype ι] (f : ι → ℚ) :
    0 ≤ sqSum f := sum_nonneg fun _ _ => mul_self_nonneg _

theorem sqSum_zero {ι : Type*} [Fintype ι] {f : ι → ℚ} (hz : sqSum f = 0) : f = 0 := by
  funext i
  exact mul_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (f := fun i => f i * f i) (fun _ _ => mul_self_nonneg _)).mp hz _ (mem_univ i))

theorem avoid_energy_rigidity (hq : 2*(d+1) < Q.card)
    (c b v : Q.powersetCard (d+1) → ℚ)
    (hz : ∀ S : Finset α, S.card ≤ d → moment v S = 0)
    (h1 : ∀ T, avoid c T ≠ 0 → v T = avoid c T)
    (h2 : ∀ T, b T ≠ 0 → v T = avoid c T)
    (h3 : ∀ T, b T ≠ 0 → c T = b T)
    (h4 : pairing c v = pairing b v) :
    c = b ∧ ∀ S : Finset α, S.card = d → moment c S = 0 := by
  let e := (-1 : ℚ) ^ (d+1)
  have he : e*e=1 := by
    dsimp [e]
    rcases neg_one_pow_eq_or ℚ (d+1) with h | h <;> rw [h] <;> simp
  have hcv : sqSum (avoid c) = pairing (avoid c) v := by
    exact sum_congr rfl fun i _ => by
      by_cases hi : avoid c i = 0
      · simp [hi]
      · rw [h1 _ hi]
  have hb : pairing b v = pairing b (avoid c) := by
    exact sum_congr rfl fun i _ => by
      by_cases hi : b i = 0
      · simp [hi]
      · rw [h2 _ hi]
  have hbc : sqSum c = sqSum b + sqSum (c-b) := by
    unfold sqSum
    rw [← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i _
    by_cases hi : b i = 0
    · simp [hi]
    · simp [Pi.sub_apply,h3 _ hi]
  have hnorm : sqSum (avoid c) = e * pairing b (avoid c) := by
    rw [hcv,avoid_adjoint,avoid_null v hz,← hb,← h4]
    unfold pairing
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by
      rw [Pi.smul_apply,smul_eq_mul,mul_left_comm]
  have h0 := sqSum_diff (avoid c) b e he
  have hge := avoid_ge hq.le c
  have hpos := sqSum_nonneg (avoid c - e • b)
  have hpos' := sqSum_nonneg (c-b)
  have hz' : sqSum (c-b) = 0 := by linarith only [h0,hge,hpos,hpos',hnorm,hbc]
  have heq : sqSum (avoid c) = sqSum c := by linarith only [h0,hge,hpos,hpos',hnorm,hbc]
  exact ⟨sub_eq_zero.mp (sqSum_zero hz'),avoid_eq_zero_moment hq heq⟩

end VCShadow
