import Omission

open Set MeasureTheory
noncomputable section
namespace V13.Partition

variable {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → E}

def compares (v : ι → E) (q : ι) (t : ℝ) :=
  ∃ a b : ι → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
    (∑ i ∈ rest q, a i) = 1 ∧ (∑ i ∈ rest q, b i) = 1-t ∧
    ∑ i ∈ rest q, (a i-b i) • v i = t • v q

theorem fiveCompare (h : Body (hull v)) (n : Fintype.card ι = 5) (q : ι)
    (ai : AffineIndependent ℝ (fun i : rest q => v i.val)) :
    compares v q (fraction v (rest q)) := by
  obtain ⟨p,eq⟩ := realizes h n q ai
  let a := omitWeight v q
  let b := omitWeight v p
  have aq : a q = 0 := omitSelf v q
  have bq : b q = fraction v (rest q) := eq
  refine ⟨a,b,nonneg h q,nonneg h p,?_,?_,?_⟩
  · have e := Finset.sum_erase_add Finset.univ a (Finset.mem_univ q)
    rw [aq,add_zero,show ∑ i, a i = 1 from sumFive h n q] at e
    exact e
  · have e := Finset.sum_erase_add Finset.univ b (Finset.mem_univ q)
    rw [bq,show ∑ i, b i = 1 from sumFive h n p] at e
    exact eq_sub_of_add_eq e
  · have e := Finset.sum_erase_add Finset.univ (fun i => (a i-b i) • v i)
      (Finset.mem_univ q)
    have full : (∑ i, (a i-b i) • v i) = 0 := by
      simp only [sub_smul,Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (samePoint h q p)
    rw [full,aq,bq,zero_sub,neg_smul,← sub_eq_add_neg] at e
    exact sub_eq_zero.mp e

theorem compares.shrink {q : ι} {t : ℝ} (h : compares v q t) {c : ℝ}
    (lo : 0 ≤ c) (hi : c ≤ 1) : compares v q (c*t) := by
  obtain ⟨a,b,pa,pb,sa,sb,eq⟩ := h
  let d (i) := c*b i+(1-c)*a i
  refine ⟨a,d,pa,fun i => add_nonneg (mul_nonneg lo (pb i))
    (mul_nonneg (sub_nonneg.mpr hi) (pa i)),sa,?_,?_⟩
  · unfold d; rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,sa,sb]; ring
  · rw [mul_smul,← eq,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul,show a i-d i=c*(a i-b i) by unfold d;ring]

theorem volumeCompare {K : Set E} (ambient : Body K) (sub : range v ⊆ K)
    (n : Fintype.card ι = 5) (q : ι)
    (ai : AffineIndependent ℝ (fun i : rest q => v i.val)) :
    compares v q (mass (region v (rest q))/mass K) := by
  have size : (rest q).card = 4 := by
    rw [rest,Finset.card_erase_of_mem (Finset.mem_univ q),Finset.card_univ,n]
  have full := (spanFull ai).mpr size
  have h := fullBody (full.mono (interior_mono (regionSub v (rest q))))
  have le : mass (hull v) ≤ mass K :=
    measureReal_mono (convexHull_min sub ambient.convex) ambient.compact.measure_ne_top
  have ratio := div_le_one_of_le₀ le ambient.pos.le
  have small := (fiveCompare h n q ai).shrink
    (div_nonneg h.pos.le ambient.pos.le) ratio
  rw [fraction,mul_comm,div_mul_div_cancel₀ h.pos.ne'] at small
  exact small

theorem widthBound {q : ι} {t : ℝ} (h : compares v q t) (u : E) (a b : ℝ)
    (lower : ∀ i, i ≠ q → a ≤ inner ℝ u (v i))
    (upper : ∀ i, i ≠ q → inner ℝ u (v i) ≤ b) :
    t * inner ℝ u (v q) ≤ b - (1-t)*a := by
  obtain ⟨x,y,px,py,sx,sy,eq⟩ := h
  have e := congrArg (fun z => inner ℝ u z) eq
  simp only [inner_sum,real_inner_smul_right,sub_mul,Finset.sum_sub_distrib] at e
  have left : (∑ i ∈ rest q, x i * inner ℝ u (v i)) ≤ b := by
    refine le_trans (Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
      (upper i ((inRest _ _).mp hi)) (px i))) ?_
    rw [← Finset.sum_mul,sx,one_mul]
  have right : (1-t)*a ≤ ∑ i ∈ rest q, y i * inner ℝ u (v i) := by
    rw [← sy,Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (lower i ((inRest _ _).mp hi)) (py i)
  linarith only [e,left,right]

end V13.Partition
