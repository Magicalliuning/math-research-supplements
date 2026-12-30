import PseudoGeometry

/-!
# Positive semidefinite matrices with zero row sums
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset
namespace QuquintRelaxation
noncomputable section

def k (h : ℝ) := h^2/23
def l (h : ℝ) := k h / 24
def B (h : ℝ) := (2*k h - h)/23
def A (h : ℝ) := -(1+4*B h+4*l h)/24

def J (h : ℝ) (u w x : F2) :=
  (A h + l h*e u w)/2 + B h*n u w 0 x - k h*d u w 0 x

def D (h : ℝ) (u w x : F2) :=
  1+h*n u w 0 x+h^2*d u w 0 x-2*J h u w x

def Y (h : ℝ) (u w x y : F2) :=
  (if x=y then D h u w x else 0) + J h u w x + J h u w y -
    k h * H u w 0 x y + l h * T u w x y

lemma ySym (h : ℝ) (u w x y) : Y h u w x y = Y h u w y x := by
  unfold Y
  rw [h_sym u w 0 x y,t_sym u w x y]
  by_cases he : x=y
  · rw [he]
  · rw [if_neg he,if_neg (Ne.symm he)]
    ring

lemma yDiag (h : ℝ) (u w x) (hu : u ≠ 0) (hw : w ≠ 0) :
    Y h u w x x = diag h u w x := by
  have ht : T u w x x = 0 := by
    simp only [T,fun z => h_diag u w z x hu hw, sum_const_zero,zero_div]
  rw [Y,if_pos rfl,ht,h_diag _ _ _ _ hu hw,D,diag_eq h u w x hu hw]
  ring

lemma yRows (h : ℝ) (u w x) : (∑ y, Y h u w x y) = 0 := by
  have card : Fintype.card F2 = 25 := by simp [F2,ZMod.card]
  have aux : (∑ y, J h u w y) = 25*((A h+l h*e u w)/2)+4*B h-k h*e u w := by
    unfold J
    rw [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,card,nsmul_eq_mul,← mul_sum,← mul_sum,nsum]
    unfold e
    push_cast
    ring
  unfold Y
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,sum_add_distrib,sum_ite_eq,
    if_pos (mem_univ _),sum_const,card_univ,card,nsmul_eq_mul,aux,← mul_sum,
    ← mul_sum,h_sum,t_sum,D,J]
  unfold A B l k
  push_cast
  ring

lemma diagSlack (h : ℝ) (hh : 0 ≤ h) (hi : h ≤ 7) (u w x) :
    2*k h*n u w 0 x + 4*l h + 1/10 ≤ D h u w x := by
  have hk : 0 ≤ k h := by unfold k; positivity
  have hl : 0 ≤ l h := by unfold l; positivity
  have hb : B h ≤ 0 := by unfold B k; nlinarith
  have hn := nnn u w 0 x
  have hn' : 0 ≤ (h - 2*k h - 2*B h) * n u w 0 x := by
    apply mul_nonneg _ hn
    unfold k at *
    nlinarith
  have hd : 0 ≤ (h^2+2*k h)*d u w 0 x := mul_nonneg (by positivity) (dnn _ _ _ _)
  have he : l h * e u w ≤ l h * 4 := mul_le_mul_of_nonneg_left (e_le _ _) hl
  have h0 : A h + 8*l h + 1/10 ≤ 1 := by unfold A B l k; nlinarith
  unfold D J
  linarith only [hn',hd,he,h0]

def form (M : F2 → F2 → ℝ) (f : F2 → ℝ) :=
  ∑ x, ∑ y, M x y * f x * f y

private lemma laplace (M : F2 → F2 → ℝ) (s : ℝ)
    (hm : ∀ x y, 0 ≤ M x y) (sym : ∀ x y, M x y = M y x) (f : F2 → ℝ)
    (hs : s^2 = 1) :
    s*form M f ≤ ∑ x, (∑ y, M x y) * (f x)^2 := by
  have p (x y) :
      2*s*(M x y*f x*f y) ≤ M x y*(f x)^2 + M x y*(f y)^2 := by
    have a := mul_nonneg (hm x y) (sq_nonneg (f x-s*f y))
    rw [sub_sq,mul_pow,hs,one_mul] at a
    linarith only [a]
  have p' := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => p x y
  have b : (∑ x, ∑ y, M x y * (f y)^2) = ∑ x, ∑ y, M x y * (f x)^2 := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [sym y x]
  simp only [← mul_sum,sum_add_distrib] at p'
  rw [b] at p'
  unfold form
  simp only [sum_mul]
  linarith only [p']

lemma centered (h : ℝ) (hh : 0 ≤ h) (hi : h ≤ 7) (u w) (f : F2 → ℝ) (hf : ∑ x, f x = 0) :
    1/10 * (∑ x, f x ^ 2) ≤ form (Y h u w) f := by
  have e1 : (∑ x, ∑ y, J h u w x*f x*f y) = 0 := by
    simp only [← mul_sum,hf,mul_zero,sum_const_zero]
  have e2 : (∑ x, ∑ y, J h u w y*f x*f y) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun x _ => ?_
    simp_rw [mul_right_comm (J h u w x) _ (f x)]
    rw [← mul_sum,hf,mul_zero]
  have eq : form (Y h u w) f = (∑ x, D h u w x*(f x)^2) -
      k h * form (H u w 0) f + l h * form (T u w) f := by
    have kd (x y) : k h * H u w 0 x y * f x * f y = k h * (H u w 0 x y * f x * f y) := by ring
    have ld (x y) : l h * T u w x y * f x * f y = l h * (T u w x y * f x * f y) := by ring
    unfold form Y
    simp only [add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,
      ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true,e1,e2,add_zero]
    simp only [kd,ld,← mul_sum]
    simp only [sq,mul_assoc]
  have he := laplace (H u w 0) 1 (hnn _ _ _) (h_sym _ _ _) f (by norm_num)
  have ht := laplace (T u w) (-1) (tnn _ _) (t_sym _ _) f (by norm_num)
  simp_rw [h_sum,one_mul] at he
  simp_rw [t_sum] at ht
  rw [← mul_sum] at ht
  have hk : 0 ≤ k h := by unfold k; positivity
  have hl : 0 ≤ l h := by unfold l; positivity
  have dsum := sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_right
    (diagSlack h hh hi u w x) (sq_nonneg (f x))
  have ex (x) : (2*k h*n u w 0 x + 4*l h + 1/10)*(f x)^2 =
      k h * (2 * n u w 0 x * (f x)^2) + l h * (4*(f x)^2) + 1/10*(f x)^2 := by ring
  simp_rw [ex,sum_add_distrib,← mul_sum] at dsum
  rw [eq]
  linarith only [dsum,mul_le_mul_of_nonneg_left he hk,mul_le_mul_of_nonneg_left ht hl]
end
end QuquintRelaxation
