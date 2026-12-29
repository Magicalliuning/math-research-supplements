import OMAStatements.S_two_ququint_maximal_stabilizer_entropy

/-!
# Rectangle incidence counts for the twenty-five-site relaxation
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset
namespace QuquintRelaxation
noncomputable section

def δ (z x : F2) : ℝ := if x=z then 1 else 0
def a (u w z x : F2) := δ z (x+w) + δ z (x+u)
def b (u w z x : F2) := δ z (x+w+u) + δ z x
def n (u w z x : F2) := a u w z x + b u w z x
def d (u w z x : F2) := δ z (x+w)*δ z (x+u) + δ z (x+w+u)*δ z x
def H (u w z x y : F2) := a u w z x * b u w z y + b u w z x * a u w z y
def T (u w x y : F2) := (∑ z, H u w z x y)/2
def e (u w : F2) := ∑ x, d u w 0 x
def diag (h : ℝ) (u w x : F2) :=
  (1+h*δ 0 (x+w))*(1+h*δ 0 (x+u)) * ((1+h*δ 0 (x+w+u))*(1+h*δ 0 x))

lemma δnn (z x) : 0 ≤ δ z x := by unfold δ; split <;> norm_num
lemma δsq (z x) : δ z x ^ 2 = δ z x := by unfold δ; split <;> norm_num
lemma δsum (x) : (∑ z, δ z x) = 1 := by simp [δ]
lemma δsum' (z) : (∑ x, δ z x) = 1 := by simp [δ]
lemma δshift (z w) : (∑ x, δ z (x+w)) = 1 :=
  (Fintype.sum_equiv (Equiv.addRight w) _ (δ z) fun _ => rfl).trans (δsum' z)
lemma nsum (u w z) : (∑ x, n u w z x) = 4 := by
  unfold n a b
  simp only [sum_add_distrib,δshift,δsum',add_assoc]
  norm_num
lemma nsum' (u w x) : (∑ z, n u w z x) = 4 := by
  unfold n a b
  simp only [sum_add_distrib,δsum]
  norm_num

lemma opposite (u w z x) (hu : u ≠ 0) (hw : w ≠ 0) :
    a u w z x * b u w z x = 0 := by
  have ex : x+w ≠ x+w+u := by simpa using hu
  have ey : x+u ≠ x+w+u := by simpa using hw
  by_cases ha : x+w=z ∨ x+u=z
  · have he : x+w+u ≠ z := by rcases ha with h|h <;> subst z <;> exact Ne.symm (by assumption)
    have h0 : x ≠ z := by
      rcases ha with h|h <;> subst z
      · simpa using hw
      · simpa using hu
    simp [b,δ,he,h0]
  · push Not at ha
    simp [a,δ,ha]

lemma n_eq (u w z x) : n u w z x = a u w z x + b u w z x := rfl

lemma cd (u w z x) :
    2*d u w z x = a u w z x ^ 2 - a u w z x + (b u w z x ^ 2 - b u w z x) := by
  unfold d a b
  linear_combination -δsq z (x+w) -δsq z (x+u) -δsq z (x+w+u) -δsq z x

lemma diag_eq (h : ℝ) (u w x) (hu : u ≠ 0) (hw : w ≠ 0) :
    diag h u w x = 1 + h * n u w 0 x + h^2 * d u w 0 x := by
  have hx := opposite u w 0 x hu hw
  have z : a u w 0 x = 0 ∨ b u w 0 x = 0 := mul_eq_zero.mp hx
  unfold diag n d
  rcases z with e|e
  · have hy : δ 0 (x+w) = 0 ∧ δ 0 (x+u) = 0 := by
      unfold a at e
      constructor <;> linarith [δnn 0 (x+w),δnn 0 (x+u)]
    rw [e,hy.1,hy.2]
    unfold b
    ring
  · have hy : δ 0 (x+w+u) = 0 ∧ δ 0 x = 0 := by
      unfold b at e
      constructor <;> linarith [δnn 0 (x+w+u),δnn 0 x]
    rw [e,hy.1,hy.2]
    unfold a
    ring

lemma dsum (u w x) : (∑ z, d u w z x) = e u w := by
  have shift (z) : d u w z x = d u w 0 (x-z) := by
    have a1 : x-z+w = x+w-z := by abel
    have b1 : x-z+w+u = x+w+u-z := by abel
    have c1 : x-z+u = x+u-z := by abel
    unfold d; rw [b1,a1,c1]; simp only [δ,sub_eq_zero]
  exact Fintype.sum_equiv (Equiv.subLeft x) _ (d u w 0) shift

lemma dnn (u w z x) : 0 ≤ d u w z x :=
  add_nonneg (mul_nonneg (δnn _ _) (δnn _ _)) (mul_nonneg (δnn _ _) (δnn _ _))
lemma nnn (u w z x) : 0 ≤ n u w z x :=
  add_nonneg (add_nonneg (δnn _ _) (δnn _ _)) (add_nonneg (δnn _ _) (δnn _ _))

lemma e_le (u w) : e u w ≤ 4 := by
  rw [← nsum u w 0]
  refine sum_le_sum fun x _ => ?_
  have h (i j) : δ 0 i*δ 0 j ≤ δ 0 i + δ 0 j := by
    unfold δ
    split_ifs <;> norm_num
  exact add_le_add (h _ _) (h _ _)

lemma h_sym (u w z x y) : H u w z x y = H u w z y x := by unfold H; ring
lemma h_diag (u w z x) (hu : u ≠ 0) (hw : w ≠ 0) : H u w z x x = 0 := by
  unfold H
  rw [mul_comm (b u w z x),opposite u w z x hu hw,zero_add]

lemma h_sum (u w z x) : (∑ y, H u w z x y) = 2 * n u w z x := by
  have ha : (∑ y, a u w z y) = 2 := by
    unfold a
    rw [sum_add_distrib,δshift,δshift]
    norm_num
  have hb : (∑ y, b u w z y) = 2 := by
    unfold b
    simp_rw [add_assoc]
    rw [sum_add_distrib,δshift,δsum']
    norm_num
  unfold H n
  rw [sum_add_distrib,← mul_sum,← mul_sum,ha,hb]
  ring

lemma t_sum (u w x) : (∑ y, T u w x y) = 4 := by
  unfold T
  rw [← sum_div,sum_comm]
  simp_rw [h_sum]
  rw [← mul_sum,nsum']
  norm_num

lemma hnn (u w z x y) : 0 ≤ H u w z x y := by
  have ha (v) : 0 ≤ a u w z v := add_nonneg (δnn _ _) (δnn _ _)
  have hb (v) : 0 ≤ b u w z v := add_nonneg (δnn _ _) (δnn _ _)
  exact add_nonneg (mul_nonneg (ha _) (hb _)) (mul_nonneg (hb _) (ha _))
lemma tnn (u w x y) : 0 ≤ T u w x y :=
  div_nonneg (sum_nonneg fun _ _ => hnn _ _ _ _ _) (by norm_num)
lemma t_sym (u w x y) : T u w x y = T u w y x := by
  unfold T
  simp_rw [fun z => h_sym u w z x y]
end
end QuquintRelaxation
