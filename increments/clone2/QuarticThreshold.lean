import Contacts
import SwapFamily

/-! A common fourth-degree test works on the entire specified moment family,
whereas even two of its members exclude any common interval majorant of degree three. -/
noncomputable section
namespace Clone2.Quartic

theorem cubic_price {p : Correction} {s : ℝ} (hs : 2 < s)
    (hv : p.valid s) (hh : p.hits) (hc : p.c4 = 0) :
    (∀ x, p.eval x = -p.c3 * loss x) ∧ 0 ≤ 1-(s+2)*p.c3 := by
  obtain ⟨h,hp⟩ := classify hs hv hh
  refine ⟨fun x => ?_,?_⟩
  · rw [h,hc];ring
  · have ha := hp (-2) le_rfl (by norm_num)
    rw [hc] at ha
    linarith

theorem no_cubic {s : ℝ} (hs : 5197/1000 ≤ s) (hs' : s ≤ 5198/1000)
    (he : s^3-2*s^2-17*s+2 = 0) {p : Correction}
    (hv : p.valid s) (hh : p.hits) (hc : p.c4 = 0) :
    0 < (swap s (7/10)).base - p.c3*(swap s (7/10)).d := by
  have h := (cubic_price (by linarith : 2 < s) hv hh hc).2
  have h1 : p.c3 ≤ 7/50 := by
    by_contra! h'
    have hm := mul_le_mul_of_nonneg_left h'.le (show 0 ≤ s+2 by linarith)
    linarith
  have hn := touch s he
  simp only [swap,moments,mA,mB,mC]
  have h2 : s^2 ≤ (5198/1000:ℝ)^2 := by nlinarith
  linarith only [h1,hn,h2,hs,hs']

theorem family {s x t : ℝ} (hs : 5197/1000 ≤ s) (hs' : s ≤ 5198/1000)
    (he : s^3-2*s^2-17*s+2 = 0) (hl : -1 ≤ x) (hu : x ≤ 1) (ht : 0 ≤ t) :
    (mix t (swap s x) (cycle s)).cost (1/4) ≤ -(9/4)*t := by
  rw [mix_cost,tight s he]
  linarith only [mul_le_mul_of_nonneg_left (all_swaps hs hs' he hl hu) ht]

theorem mixture {I : Type} [Fintype I] {s : ℝ} (hs : 5197/1000 ≤ s) (hs' : s ≤ 5198/1000)
    (he : s^3-2*s^2-17*s+2 = 0) (x a : I → ℝ)
    (hl : ∀ i, -1 ≤ x i) (hu : ∀ i, x i ≤ 1) (ha : ∀ i, 0 ≤ a i) :
    (1-∑ i,a i)*(cycle s).cost (1/4) + (∑ i,a i*(swap s (x i)).cost (1/4))
      ≤ -(9/4)*∑ i,a i := by
  rw [tight s he,mul_zero,zero_add,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  linarith only [mul_le_mul_of_nonneg_left (all_swaps hs hs' he (hl i) (hu i)) (ha i)]

end Clone2.Quartic
