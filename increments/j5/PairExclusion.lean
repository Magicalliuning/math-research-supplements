import RankTwo

/-! Coupled rank-one/rank-two subtraction and its exact effect on the scalar
purity excess. -/
noncomputable section
open Matrix
open scoped Real
namespace Qutrit

def tiltTwo (x : Spec) : ℝ := 8*√2*(x 0+x 1) - (1+2*√2)*total x
def quadratic (x : Spec) (s t : ℝ) : ℝ :=
  excess x - 2*s*tilt x - 2*t*tiltTwo x + 15*s^2 +
    2*(10*√2-11)*s*t + (15-4*√2)*t^2

theorem total_double (x : Spec) (s t : ℝ) :
    total (doubleClip x s t) = total x - 11*s - (9+2*√2)*t := by
  rw [← total_clipped]
  norm_num [total,doubleClip,headVec,Fin.sum_univ_succ]
  ring!

theorem square_change (x : Spec) (s t : ℝ) :
    squareSum (doubleClip x s t) = squareSum (clipped x s) -
      2*t*(total x - 11*s + √2*(x 0+x 1-4*s)) + (13+4*√2)*t^2 := by
  have hr := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  norm_num [squareSum,doubleClip,clipped,total,headVec,Fin.sum_univ_succ]
  linear_combination (2*t^2)*hr

theorem excess_double (x : Spec) (s t : ℝ) :
    excess (doubleClip x s t) = quadratic x s t := by
  have hh := excess_clipped x s
  rw [excess,total_clipped] at hh
  rw [excess,total_double,square_change,quadratic,tiltTwo]
  have hr := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  linear_combination hh - (4*t^2)*hr

theorem joint_test {x : Spec} (hx : Feasible x) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hm : 11*s + (9+2*√2)*t < total x) (hq : quadratic x s t ≤ 0) : ASep x := by
  apply double_sep hx hs ht
  · rw [total_double]; linarith
  · rwa [excess_double]

def threeLevel : Spec := fun i =>
  if i.val = 0 then 25 else if i.val = 1 then 20 else 10

theorem three_test : (H threeLevel 5 6).PosSemidef := by
  apply (psd_iff (H_symm ..)).mpr
  intro z
  have he : z ⬝ᵥ (H threeLevel 5 6 *ᵥ z) =
      (20*z 1 - 15*z 0)^2/20 + (20*z 2 - 10*z 0)^2/20 + 15/4*(z 0)^2 := by
    norm_num [H,threeLevel,mulVec,dotProduct,Fin.sum_univ_succ]
    ring!
  rw [he]
  positivity

theorem three_feasible : Feasible threeLevel := by
  refine ⟨?_,?_,three_test,?_⟩
  · apply sorted <;> norm_num [threeLevel]
  · intro i; fin_cases i <;> norm_num [threeLevel]
  · have he : H threeLevel 6 5 = H threeLevel 5 6 := by norm_num [H,threeLevel]
    rw [he]; exact three_test

theorem sqrt_bounds : (1414 : ℝ)/1000 < √2 ∧ √2 < 1415/1000 := by
  have hr := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  constructor <;> nlinarith [Real.sqrt_nonneg (2 : ℝ)]

theorem three_gain :
    Feasible threeLevel ∧ total threeLevel = 115 ∧ ¬ WeakPass threeLevel ∧
    (∀ t : ℝ, 0 < excess (doubleClip threeLevel 0 t)) ∧ ASep threeLevel := by
  have hS : total threeLevel = 115 := by norm_num [total,threeLevel,Fin.sum_univ_succ]
  have he : excess threeLevel = 575 := by
    norm_num [excess,threeLevel,squareSum,total,Fin.sum_univ_succ]
  have hl : tilt threeLevel = 55 := by rw [tilt,hS]; norm_num [threeLevel]
  have hm : tiltTwo threeLevel = 130*√2 - 115 := by
    rw [tiltTwo,hS]; norm_num [threeLevel]; ring
  obtain ⟨ha,hb⟩ := sqrt_bounds
  refine ⟨three_feasible,hS,down_failure three_feasible.1 (by rw [he,hl]; norm_num),?_,?_⟩
  · intro t
    have hq : 0 < 15-4*√2 := by linarith
    have hh : 0 < (15-4*√2)*575 - (130*√2-115)^2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    rw [excess_double,quadratic,he,hl,hm]
    apply pos_of_mul_pos_right _ hq.le
    nlinarith [sq_nonneg ((15-4*√2)*t-(130*√2-115))]
  · apply joint_test (s := 2) (t := 7) three_feasible (by norm_num) (by norm_num)
    · rw [hS]; linarith
    · rw [quadratic,he,hl,hm]; linarith

#print axioms joint_test
#print axioms three_gain
end Qutrit
