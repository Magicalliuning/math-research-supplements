import PseudoGram

/-!
# Dependence only on the two multiplicity lists
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset
namespace QuquintRelaxation
noncomputable section

def plus (u w x y z : F2) := a u w z x + b u w z y
def mult (p q : F2 → ℝ) (z : F2) := (p z ^ 2 - p z + (q z ^ 2 - q z))/2
def feature (h : ℝ) (p q : F2 → ℝ) :=
  A h + B h*(p 0 + q 0) - k h*mult p q 0 + l h/2 * ∑ z, mult p q z

lemma count_pair (u w x y z : F2) :
    mult (plus u w x y) (plus u w y x) z =
      d u w z x + d u w z y + H u w z x y := by
  unfold mult plus H
  linear_combination -cd u w z x/2 - cd u w z y/2

lemma feature_sym (h : ℝ) (p q : F2 → ℝ) : feature h p q = feature h q p := by
  have e : mult p q = mult q p := by funext z; unfold mult; ring
  unfold feature
  rw [e,add_comm (p 0) (q 0)]

lemma shared (h : ℝ) (u w x y : F2) (he : x ≠ y) :
    Y h u w x y = feature h (plus u w x y) (plus u w y x) := by
  unfold feature
  simp_rw [count_pair,sum_add_distrib,dsum]
  rw [Y,if_neg he,J,J,T]
  unfold plus n
  ring

lemma constantForm (M : F2 → F2 → ℝ) (f : F2 → ℝ)
    (h : ∀ x, (∑ y, M x y) = 0) (hs : ∀ x y, M x y = M y x) (c : ℝ) :
    form M (fun x => f x - c) = form M f := by
  have e (x y) :
      M x y * (f x-c) * (f y-c) =
        M x y*f x*f y - (f x*c)*M x y - (f y*c)*M x y + c^2*M x y := by ring
  have zero : (∑ x, ∑ y, f y*c*M x y) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun y _ => ?_
    rw [← mul_sum]
    have t : (∑ x, M x y) = 0 := (sum_congr rfl fun x _ => hs x y).trans (h y)
    rw [t,mul_zero]
  unfold form
  simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum,h,mul_zero,
    zero,sub_zero,add_zero]

theorem psd (h : ℝ) (hh : 0 ≤ h) (hi : h ≤ 7) (u w) (f : F2 → ℝ) :
    0 ≤ form (Y h u w) f := by
  let c := (∑ x, f x)/25
  have ad : (∑ x, (f x - c)) = 0 := by
    rw [sum_sub_distrib,sum_const,card_univ,show Fintype.card F2 = 25 by simp [F2,ZMod.card],nsmul_eq_mul]
    unfold c
    push_cast
    ring
  rw [← constantForm _ f (yRows h u w) (ySym h u w) c]
  exact le_trans (by positivity) (centered _ hh hi u w _ ad)

def hot : ℝ := 1 + Real.sqrt 26
def prob (x : F2) := (1 + hot * δ 0 x) / (25+hot)
lemma range_hot : 0 ≤ hot ∧ hot ≤ 7 := by
  unfold hot
  refine ⟨by positivity,?_⟩
  have h : Real.sqrt 26 ≤ 6 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  linarith
lemma hot_eq : hot^2 = 2*hot+25 := by
  unfold hot
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 26)]
lemma pos (x : F2) : 0 < prob x := by
  have := δnn 0 x
  have := range_hot.1
  unfold prob
  positivity
lemma normProb : (∑ x, prob x) = 1 := by
  have hz := range_hot.1
  unfold prob
  rw [← sum_div,sum_add_distrib,← mul_sum,δsum',sum_const,card_univ,
    show Fintype.card F2 = 25 by simp [F2,ZMod.card],nsmul_eq_mul]
  push_cast
  rw [mul_one,mul_one,div_self (by positivity)]

lemma collision (u : F2) : (∑ x, prob (x+u)*prob x) = if u=0 then 1/13 else 1/26 := by
  have e (x) : prob (x+u)*prob x =
      (1+hot*(δ 0 (x+u)+δ 0 x) + hot^2 * (δ 0 (x+u)*δ 0 x))/(25+hot)^2 := by
    unfold prob
    rw [div_mul_div_comm, ← pow_two]
    congr 1
    ring
  have hh := range_hot.1
  have hc : (∑ x, δ 0 (x+u)*δ 0 x) = if u=0 then 1 else 0 := by
    rw [sum_eq_single 0 (fun x _ hx => by simp [δ,hx]) (by simp)]
    simp [δ]
  simp_rw [e]
  rw [← sum_div,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    sum_add_distrib,δshift,δsum',hc,sum_const,card_univ,
    show Fintype.card F2 = 25 by simp [F2,ZMod.card],nsmul_eq_mul]
  push_cast
  split <;> field_simp <;> nlinarith [hot_eq]
end
end QuquintRelaxation
