import Transfer
import Regime
open scoped Real
namespace Wave.Mom
noncomputable section
variable {n : ℕ}

structure Parts (p : Par n) (x : Fin n → ℝ) (r : ℝ) (z : Fin 4 → ℝ) (T F : ℝ) : Prop where
  top : n * p.m ≤ ∑ i,x i
  low : ∀ i, z i ∈ Set.Icc (-1/2:ℝ) (1/2)
  middle : 0 ≤ r ∧ r ≤ 1/2
  tr : (∑ i,x i) + r + (∑ i,z i) = 1
  two : T = p2 x + r^2 + p2 z
  four : F = p4 x + r^4 + p4 z
  maxT : T ≤ 1

def high (p : Par n) (T : ℝ) :=
  cost n p.a p.b p.m (T-base p) + 4*p.y^4

theorem cap_cost {p : Par n} (g : Good p) {u V v : ℝ}
    (hu : p.m ≤ u) (hV : 0 ≤ V) (hv : v=V+n*(u^2-p.m^2)) (ht : V ≤ 1-base p) :
    cost n p.a p.b u V ≤ cost n p.a p.b p.m v := by
  apply move_cost g.card g.mp hu g.ap g.coef hV hv (ht.trans g.test1)
  by_cases hp : 0 ≤ 6-2*n*p.b
  · exact (mul_le_mul_of_nonneg_left ht hp).trans g.test2
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) hV).trans (by positivity)
theorem extend_cost {p : Par n} (g : Good p) {v d : ℝ} (hv : 0 ≤ v) (hd : v ≤ d) :
    cost n p.a p.b p.m v + 6*p.m^2*(d-v) ≤ cost n p.a p.b p.m d := by
  have h := mul_le_mul hd (Real.sqrt_le_sqrt hd) (Real.sqrt_nonneg _) (hv.trans hd)
  have h2 := (sq_le_sq₀ hv (hv.trans hd)).mpr hd
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg g.mp g.ap),
    mul_le_mul_of_nonneg_left h2 g.bp]

theorem tail_cost {p : Par n} (g : Good p) (r : ℝ) (z : Fin 4 → ℝ)
    (hr : 0 ≤ r ∧ r ≤ 1/2) (hz : ∀ i, z i ∈ Set.Icc (-1/2:ℝ) (1/2))
    (hd : (∑ i,z i) ≤ 4*p.y) :
    0 ≤ r^2+p2 z-4*p.y^2 ∧
      r^4+p4 z ≤ 4*p.y^4 + 6*p.m^2*(r^2+p2 z-4*p.y^2) := by
  have he := center_two z p.y
  rw [Nat.cast_ofNat] at he
  have ht := mul_nonneg (neg_nonneg.mpr g.yn) (sub_nonneg.mpr hd)
  have h0 := p2_nn (center z p.y)
  constructor
  · linarith only [he,ht,h0,sq_nonneg r]
  have hq := tail_all g.yn z hz g.tail
  have hmid : r^2 ≤ 6*p.m^2 := by
    linarith only [g.tail,g.yn,sq_nonneg p.y,mul_nonneg (sub_nonneg.mpr hr.2)
      (show 0 ≤ 1/2+r by linarith only [hr.1])]
  have hh := mul_le_mul_of_nonneg_right g.linear ht
  change p4 z ≤ 4*p.y^4+4*p.y^3*((∑ i,z i)-4*p.y)+6*p.m^2*p2 (center z p.y) at hq
  rw [he] at hq
  linarith only [hh,hq,mul_le_mul_of_nonneg_right hmid (sq_nonneg r)]

theorem global_upper {p : Par n} (g : Good p) {x : Fin n → ℝ} {r : ℝ} {z : Fin 4 → ℝ}
    {T F : ℝ} (h : Parts p x r z T F) : base p ≤ T ∧ F ≤ high p T := by
  let u := (∑ i,x i)/n
  let V := p2 (center x u)
  let v := p2 x-n*p.m^2
  have hu : p.m ≤ u := (le_div_iff₀ g.card).mpr (by rw [mul_comm]; exact h.top)
  have hs : (∑ i,x i)=n*u := by rw [show u = (∑ i,x i)/n from rfl,mul_div_cancel₀ _ g.card.ne']
  have hv : v = V+n*(u^2-p.m^2) := by
    unfold v V
    rw [center_two,hs]
    ring
  have hV : 0 ≤ V := p2_nn _
  have hv0 : 0 ≤ v := by
    rw [hv]
    exact add_nonneg hV (mul_nonneg g.card.le
      (sub_nonneg.mpr ((sq_le_sq₀ g.mp (g.mp.trans hu)).mpr hu)))
  have htail := tail_cost g r z h.middle h.low (by linarith only [h.tr,h.top,h.middle.1,g.tot])
  have hcost : T-base p-v = r^2+p2 z-4*p.y^2 := by rw [h.two,base]; unfold v; ring
  have hd : v ≤ T-base p := by linarith only [hcost,htail.1]
  have hVv : V ≤ v := by
    rw [hv]
    exact le_add_of_nonneg_right (mul_nonneg g.card.le
      (sub_nonneg.mpr ((sq_le_sq₀ g.mp (g.mp.trans hu)).mpr hu)))
  have ht : V ≤ 1-base p := by linarith only [hVv,hd,h.maxT]
  have hs0 := (upper_at_mean g.fourth g.card (g.mp.trans hu) hs g.ap g.third).trans
    (cap_cost g hu hV hv ht)
  have hc := extend_cost g hv0 hd
  rw [hcost] at hc
  refine ⟨by linarith only [hv0,hd],?_⟩
  rw [high,h.four]
  linarith only [hs0,hc,htail.2]

end
end Wave.Mom

#print axioms Wave.Mom.global_upper
