import Weights
namespace Wave

def ScalarBound (m t : ℝ) : Prop :=
  ∀ (w : Weights m) (x y z : ℝ), 0 ≤ x → 0 ≤ y → 0 ≤ z →
    t*w.value x y z ≤ (1+t)*(x^2+y^2+z^2)

namespace Weights
variable {m : ℝ}
def ab (w : Weights m) : Weights m :=
  ⟨w.b,w.a,w.c,w.d,w.f,w.e,w.hb,w.ha,w.hc,w.hd,w.hf,w.he,by linarith only [w.total]⟩
def bc (w : Weights m) : Weights m :=
  ⟨w.a,w.c,w.b,w.e,w.d,w.f,w.ha,w.hc,w.hb,w.he,w.hd,w.hf,by linarith only [w.total]⟩

theorem by_order {t : ℝ}
    (h : ∀ (w : Weights m) (x y z : ℝ), 0 ≤ z → z ≤ y → y ≤ x →
     t*w.value x y z ≤ (1+t)*(x^2+y^2+z^2)) : ScalarBound m t := by
  intro w x y z hx hy hz
  unfold value
  have hh : ∀ (w : Weights m) (x y z : ℝ), 0 ≤ x → 0 ≤ y → 0 ≤ z → y ≤ x →
      t*w.value x y z ≤ (1+t)*(x^2+y^2+z^2) := by
    intro a p q r _hp hq hr hqp
    rcases le_total r q with hrq|hqr
    · exact h a p q r hr hrq hqp
    rcases le_total r p with hrp|hpr
    · have hev := h a.bc p r q hq hqr hrp
      simp only [bc,value] at hev
      unfold value
      linarith only [hev]
    · have hev := h a.bc.ab r p q hq hqp hpr
      simp only [ab,bc,value] at hev
      unfold value
      linarith only [hev]
  rcases le_total y x with hyx|hxy
  · exact hh w x y z hx hy hz hyx
  · have hev := hh w.ab y x z hy hx hz hxy
    simp only [ab,value] at hev
    linarith only [hev]

theorem s4 {t : ℝ} (ht : 0 ≤ t) (h : t ≤ t4) : ScalarBound 5 t := by
  apply by_order
  intro w x y z hz hy hx
  exact (mul_le_mul_of_nonneg_left (w.five hz hy hx) ht).trans (pure4 ht h x y z)
theorem s5 {t : ℝ} (ht : 0 ≤ t) (h : t ≤ t5) : ScalarBound 4 t := by
  apply by_order
  intro w x y z hz hy hx
  exact (mul_le_mul_of_nonneg_left (w.four hz hy hx) ht).trans (pure5 ht h x y z)
theorem s6 {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 2) : ScalarBound 3 t := by
  apply by_order
  intro w x y z hz hy hx
  exact (mul_le_mul_of_nonneg_left (w.three hz hy hx) ht).trans (pure6 ht h x y z)
end Weights
end Wave
#print axioms Wave.Weights.s4
#print axioms Wave.Weights.s5
#print axioms Wave.Weights.s6
