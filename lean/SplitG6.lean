import UpperSix
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Mom
open Wave.Witness
noncomputable section

def hSmall (t : ℝ) := (826/1000:ℝ)^4+(53/100:ℝ)^2*(t-(826/1000:ℝ)^2)
def hLarge (t : ℝ) := (826/1000:ℝ)^4+(t-(826/1000:ℝ)^2-16/1000)^2+(16/1000:ℝ)^2

theorem seven_lb (z : Fin 7 → ℝ) (hz : ∑ i, z i ≤ -(34/100:ℝ)) :
    16/1000 ≤ p2 z := by
  have r := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 7 => (1:ℝ)) z
  norm_num at r
  unfold p2
  nlinarith only [r,hz]

theorem split_small {w : Spec} (h : Wprop w)
    (hl : 810/1000 < w 0) (hu : w 0 ≤ 826/1000)
    (hy : w 1 ≤ 53/100) : p4 w ≤ hSmall (p2 w) := by
  let u := fun i : Fin 8 => w i.succ
  have hr : p4 u ≤ (53/100:ℝ)^2 * p2 u := by
    rw [p4,p2,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have e : u i ≤ 53/100 :=
      (h.sorted (show (1:Nine) ≤ i.succ by change 1 ≤ i.val+1; omega)).trans hy
    have f : -1/2 ≤ u i := h.edge _
    rw [show u i^4=u i^2*u i^2 by ring]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith only [mul_nonneg (sub_nonneg.mpr e) (show 0 ≤ 53/100+u i by linarith)]
  have ht : p2 w = w 0^2+p2 u := by rw [p2,Fin.sum_univ_succ]; rfl
  have hf : p4 w = w 0^4+p4 u := by rw [p4,Fin.sum_univ_succ]; rfl
  have e : 0 ≤ (826/1000:ℝ)^2 - w 0^2 :=
    sub_nonneg.mpr ((sq_le_sq₀ (by linarith only [hl]) (by norm_num)).mpr hu)
  have f : 0 ≤ (826/1000:ℝ)^2 + w 0^2 - (53/100:ℝ)^2 := by linarith [sq_nonneg (w 0)]
  unfold hSmall
  linarith only [ht,hf,hr,mul_nonneg e f]

theorem split_large {w : Spec} (h : Wprop w)
    (hl : 810/1000 < w 0) (hu : w 0 ≤ 826/1000)
    (hy : 53/100 ≤ w 1) : p4 w ≤ hLarge (p2 w) := by
  let z := fun i : Fin 7 => w i.succ.succ
  have ht : p2 w = w 0^2+(w 1^2+p2 z) := by
    rw [p2,Fin.sum_univ_succ,Fin.sum_univ_succ]; rfl
  have hf : p4 w = w 0^4+(w 1^4+p4 z) := by
    rw [p4,Fin.sum_univ_succ,Fin.sum_univ_succ]; rfl
  have he : w 0+(w 1+∑ i, z i) = 1 := by
    have e := h.tr
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at e
    exact e
  have h1 : 0 ≤ w 1^2-16/1000 := by nlinarith only [hy]
  have h2 := sub_nonneg.mpr (seven_lb z (by linarith only [he,hy,hl]))
  have hs : w 1^4 + p4 z ≤ (p2 w - w 0^2 -16/1000)^2+(16/1000:ℝ)^2 := by
    rw [ht]
    linarith only [fourth_easy z,mul_nonneg h1 h2]
  have e : 0 ≤ (826/1000:ℝ)^2 - w 0^2 :=
    sub_nonneg.mpr ((sq_le_sq₀ (by linarith only [hl]) (by norm_num)).mpr hu)
  have f : 0 ≤ (826/1000:ℝ)^2 + w 0^2 + 16/1000 - p2 w := by
    nlinarith only [hl,h.pure]
  unfold hLarge
  linarith only [hf,hs,mul_nonneg e f]

theorem split_head {w : Spec} (h : Wprop w)
    (hl : 810/1000 < w 0) (hu : w 0 ≤ 826/1000) :
    p4 w ≤ hSmall (p2 w) ∨ p4 w ≤ hLarge (p2 w) := by
  rcases le_total (w 1) (53/100) with e|e
  · exact Or.inl (split_small h hl hu e)
  · exact Or.inr (split_large h hl hu e)
end
end Wave.Mom
#print axioms Wave.Mom.split_head
