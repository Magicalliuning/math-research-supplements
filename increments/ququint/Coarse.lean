import CoarseData
import Alignment

/-!
# The full axial edges and the populations do not determine E
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset QuquintDeficit
open QuquintAlignment
namespace QuquintCoarse
noncomputable section

def h : ℂ := ((Real.sqrt 291 : ℝ) : ℂ)⁻¹
def state (z : F2 → ℤ) (x : F2) : ℂ := h * (z x : ℂ)
def plus := state (values 4)
def minus := state (values (-4))
def edge (ψ : F2 → ℂ) (u x : F2) := star (ψ (x+u)) * ψ x

lemma scale : ‖h‖^2 = 1/291 := by
  unfold h
  rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),inv_pow,
    Real.sq_sqrt (by norm_num),one_div]

lemma isq (n : ℤ) : ‖(n:ℂ)‖^2 = ((n^2:ℤ):ℝ) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [sq]

lemma site (z : F2 → ℤ) (x) : ‖state z x‖^2 = ((z x ^ 2:ℤ):ℝ)/291 := by
  rw [state,norm_mul,mul_pow,scale,isq]
  ring

lemma normal (z : F2 → ℤ) (hn : normI z = 291) : IsNormalized (state z) := by
  unfold IsNormalized
  simp_rw [site]
  unfold normI at hn
  rw [← sum_div,← Int.cast_sum,hn]
  norm_num

lemma col (z : F2 → ℤ) (u) : C (state z) u = (colI z u : ℝ)/291^2 := by
  unfold C colI
  simp_rw [site]
  rw [Int.cast_sum,sum_div]
  refine sum_congr rfl fun x _ => ?_
  push_cast
  ring

lemma corr (z : F2 → ℤ) (u w) : G (state z) u w =
    (star h*h*(h*star h)) * (rectI z u w : ℂ) := by
  unfold G state rectI
  rw [Int.cast_sum,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [star_mul,star_intCast,Int.cast_mul]
  ring

lemma en (z : F2 → ℤ) : off (state z) = (energyI z : ℝ)/291^4 := by
  unfold off energyI
  rw [Int.cast_sum,sum_div]
  refine sum_congr rfl fun u _ => ?_
  rw [Int.cast_sum,sum_div]
  refine sum_congr rfl fun w _ => ?_
  rw [corr,norm_mul,mul_pow,isq]
  simp only [norm_mul,norm_star,mul_pow,scale]
  ring

lemma sameMag (x) : ‖plus x‖ = ‖minus x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [plus,minus,site,site,sameSite]

lemma sameC : C plus = C minus := by
  funext u
  unfold C
  simp_rw [sameMag]

lemma sameV : V plus = V minus := by unfold V; rw [sameC]

lemma edge_eq (u) (hu : u ∈ axes) (x) : edge plus u x = edge minus u x := by
  have eq (z : F2 → ℤ) : edge (state z) u x =
      star h*h*((z (x+u)*z x : ℤ):ℂ) := by
    unfold edge state
    simp only [star_mul,star_intCast,Int.cast_mul]
    ring
  rw [plus,minus,eq,eq,sameEdge u hu x]

lemma G_eq (u) (hu : u ∈ axes) (w) : G plus u w = G minus u w := by
  have e (z) : G z u w = ∑ x, edge z u (x+w) * star (edge z u x) := by
    refine sum_congr rfl fun x _ => ?_
    simp only [edge,star_mul,star_star]
    ring
  rw [e,e]
  simp_rw [edge_eq u hu]

lemma margins (u) (hu : u ∈ axes) : d plus u = d minus u := by
  unfold d
  simp_rw [sameC,G_eq u hu]

lemma samePower (u) (hu : u ∈ axes ∨ u=0) (v) : power plus u v = power minus u v := by
  have ha (x) : edge plus u x = edge minus u x := by
    rcases hu with hu|rfl
    · exact edge_eq u hu x
    · unfold edge
      rw [add_zero,mul_comm,mul_comm (star (minus x)),Complex.star_def,
        Complex.mul_conj',Complex.mul_conj',sameMag]
  unfold power
  congr 2
  refine sum_congr rfl fun x _ => ?_
  rw [mul_right_comm,mul_right_comm (star (minus (x+u)))]
  exact congrArg (fun a => a * ω ^ (dot v x).val) (ha x)

lemma unitA : IsNormalized plus := normal _ normA
lemma unitB : IsNormalized minus := normal _ normB

theorem inWindow : QuquintFrame.window plus ∧ QuquintFrame.window minus := by
  rw [QuquintHalf.window_iff plus unitA, QuquintHalf.window_iff minus unitB,← sameC]
  suffices h1 : (C plus 0 - 1/13)^2 + (∑ u ∈ S, (C plus u - 1/26)^2) < 6/105625 from ⟨h1,h1⟩
  have e : (C plus 0 - 1/13)^2 + (∑ u ∈ S, (C plus u - 1/26)^2) =
      (windowI (values 4) : ℝ) / (676 * 291^4) := by
    unfold plus windowI
    rw [Int.cast_add,Int.cast_sum,add_div,sum_div]
    congr 1
    · rw [col]
      push_cast
      ring
    · refine sum_congr rfl fun u _ => ?_
      rw [col]
      push_cast
      ring
  rw [e,windowA]
  norm_num

theorem differentEnergy :
    off plus = 855145484 / 291^4 ∧ off minus = 583869772 / 291^4 ∧
    off minus < off plus := by
  rw [plus,minus,en,en,energyA,energyB]
  norm_num

theorem purityGap : 49/625 < purity minus ∧
    purity plus - purity minus = 271275712 / 291^4 := by
  obtain ⟨a,b,_⟩ := differentEnergy
  have h₁ := formula plus unitA
  have h₂ := formula minus unitB
  rw [sameC,sameV] at h₁
  have part : purity minus = C minus 0^2 + 2*(∑ u ∈ S, C minus u ^ 2) + off minus :=
    (OMA.P_two_ququint_maximal_stabilizer_entropy_R2_H1.proof_H1 minus unitB).2
  constructor
  · have hle : off minus ≤ purity minus := by
      rw [part]
      exact le_add_of_nonneg_left (by positivity)
    linarith only [hle,b]
  · linarith only [a,b,h₁,h₂]

theorem interior (ψ : F2 → ℂ) (hw : QuquintFrame.window ψ) :
    let c := C ψ 0
    1/25 < c ∧ c < 37/325 ∧ V ψ < 13/12*(c-1/25)*(37/325-c) := by
  intro c
  have hv : 0 ≤ V ψ := by unfold V; positivity
  have h : 25/24 * (c-1/13)^2 + V ψ/2 < 6/105625 := by
    unfold V
    rw [mul_div_cancel_left₀ _ (show (2:ℝ) ≠ 0 by norm_num)]
    exact hw
  obtain ⟨lo,hi,_,g⟩ := QuquintBridge.interval c (V ψ) hv h
  exact ⟨by linarith, by linarith, by linarith⟩

end
end QuquintCoarse
