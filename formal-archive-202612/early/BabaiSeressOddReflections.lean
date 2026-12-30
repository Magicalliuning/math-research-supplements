import Mathlib

/-!
# 圆周反射与交错群生成集的奇圈

取 n=4k+1≥5，在 Z/nZ 上令 r(x)=−x，a(x)=x+1，b=(−1,0,1)。
生成集 S={r,ar,br} 由三个偶对合组成。r 有 2k 个换位，a 是奇长度循环，
b 是三循环，且 r 共轭 a、b 分别为它们的逆。由 (ar)r=a、(br)r=b，
群中含有每个相邻三循环，故恰为 A_n。

令 |x| 表示 x 到零的最短圆周距离。r 和 ar 都是反射，br 和 r 的逐点
距离总和为 4，因为 b 将三个点分别移动 1,1,2 步。对于任何长 l 的奇词，
归纳地取一个模型反射 x↦t−x，实际置换与它的距离总和至多 4l。如果该词等于
恒等，那么这个和等于 ∑_x |2x−t|=(n²−1)/4。下方定理核验任意字母满足此种
近似时的累积误差、求和公式以及三个具体字母的下界。

此族也有二次上界。对任意偶置换，在按 0,…,n−1 排列的像列表中从左到右
归位。第 i 步找到应置于 i 的符号的位置 j。在 j−i≥2 时，用连续三位置
的旋转使该符号左移两格，直至只差零格或一格。若差一格，旋转以 i 开始
的三位置使它归位。处理 i=0,…,n−3 后，最后两项由偶性决定。每次旋转是
a^h b^{±1} a^(−h)，其中 h 是三位置的中心。每轮至多 n 次旋转，各中心单调
不增，故把相邻的 a 幂合并后，该轮初始、途中和收尾的 a 字母总数至多 3n。
于是 r 在 a,b 的对称字母表下有长度至多 4n² 的词。把各字母换成 S 中两个
对合的积，再补一个 r，就得到长度至多 8n²+1 的奇关系。故这三个生成元的
最短奇圈长为 Θ(n²)。所有 n 的普适多项式上界仍待证明。

## 同一个生成集在少数指定点上的奇词

设 2≤j≤n，令 q_j 是在各个有序互异 j 元组上取最坏情形的最短奇返回字长。
在这组三个字母下 q_j=Θ(jn)，上下界使用绝对常数。上面归位一项的算法每次
只花至多 4n 个 a,b 字母。对 j≤n−2，将任意两个有序元组分别送到自然次序的
前 j 个点，随后反向连接，就能用至多 8jn 个 a,b 字母在它们之间搬运。取输入为
原元组经 r 的像，输出为原元组。每个 a,b 字母换成两个 S 字母，再计入开头的 r，
得到不超过 16jn+1 的奇返回词。j=n−1,n 时可使用全群的上述奇关系。

对下界，写 n=4k+1，选取 ⌊j/2⌋ 个互不相交的点对 (x,x+k)。这是可行的，
因为加 k 是一个 n 循环，可隔一条边取一对。若 j 为奇数再补一个点。任何奇词
的模型反射写作 t−x。如果该词固定了所选点对，两个端点贡献的误差至少为
|2(x+k)−2x|=2k，与 t 无关。因此 4l≥2k⌊j/2⌋。固定数量的指定点全都能够
在 O(n) 步内按奇数长度返回，而同时固定所有点需要 Θ(n²) 步。

还有一个对事后挑选不动点也有效的界。若某个长 l 的奇词有 F 个不动点，则
4l≥⌊F²/4⌋。这些不动点的 2x−t 两两不同。整个圆周按到零距离递增排列后，
距离列表是 0,1,1,2,2,…,2k,2k；取 F 项的最小和在 F=2j 时为 j²，在
F=2j+1 时为 j(j+1)。因此即使只要求找到一个固定 37% 点的奇词，这个例子也
需要二次量级的字长。此计数是从 Lean 核验的逐点误差估计得到的书面推论。

在独立穷举中，从单位元出发，将状态记为（置换，字长模 2）。对 n=5 和 n=9，
在每个奇偶层分别到达了 60 和 181440 个群元素。逐层记录固定每个点集的
最短奇词，再按点集大小取最大值。包括空元组在内，n=5 得到 1,3,7,9,9,9；
n=9 得到 1,7,17,21,25,25,29,31,31,31。上面的渐近证明独立于这些数据。
-/

namespace BabaiSeressOddReflections

open Finset Equiv

def arc {n : ℕ} (x : ZMod n) := x.valMinAbs.natAbs

private theorem arc_triangle {n : ℕ} (x y : ZMod n) : arc (x+y) ≤ arc x + arc y :=
  (ZMod.natAbs_valMinAbs_add_le x y).trans (Int.natAbs_add_le ..)

private theorem arc_neg {n : ℕ} (x : ZMod n) : arc (-x) = arc x :=
  ZMod.natAbs_valMinAbs_neg x

private theorem word_error {n E : ℕ} [NeZero n] (w : List (Perm (ZMod n)))
    (near : ∀ s ∈ w, ∃ t, ∑ x, arc (s x - (t-x)) ≤ E) :
    ∃ t, ∑ x, arc (w.prod x - ((-1 : ZMod n)^w.length*x+t)) ≤ w.length*E := by
  induction w with
  | nil => exact ⟨0, by simp [arc, ZMod.valMinAbs_zero]⟩
  | cons s w ih =>
    obtain ⟨t, ht⟩ := near s (by simp)
    obtain ⟨v, hv⟩ := ih (fun g hg => near g (by simp [hg]))
    refine ⟨t-v, ?_⟩
    let e (x : ZMod n) := s (w.prod x) - (t - w.prod x)
    let f (x : ZMod n) := w.prod x - ((-1 : ZMod n)^w.length*x+v)
    calc
      _ = ∑ x, arc (e x + -f x) := by
        apply sum_congr rfl; intro x _
        congr 1
        simp only [List.prod_cons, Equiv.Perm.mul_apply, List.length_cons, pow_succ, e, f]
        ring
      _ ≤ ∑ x, (arc (e x) + arc (f x)) := by
        apply sum_le_sum; intro x _
        simpa only [arc_neg] using arc_triangle (e x) (-f x)
      _ ≤ E + w.length*E := by
        rw [sum_add_distrib]
        apply Nat.add_le_add _ hv
        exact (Equiv.sum_comp w.prod (fun z => arc (s z - (t-z)))).le.trans ht
      _ = _ := by simp [Nat.succ_mul, Nat.add_comm]

private theorem sum_arc (m : ℕ) :
    ∑ x : ZMod (2*m+1), arc x = m*(m+1) := by
  simp only [arc, ZMod.valMinAbs_natAbs_eq_min]
  change (∑ x : Fin (2*m+1), min x.val (2*m+1-x.val)) = _
  rw [Fin.sum_univ_eq_sum_range (fun j => min j (2*m+1-j))]
  let F (j : ℕ) := min j (2*m+1-j)
  change ∑ j ∈ range (2*m+1), F j = _
  rw [show 2*m+1 = (m+1)+m by omega, sum_range_add]
  have lo : ∑ i ∈ range (m+1), F i = ∑ i ∈ range (m+1), i := by
    apply sum_congr rfl; intro i hi
    have := mem_range.mp hi
    exact min_eq_left (by omega)
  have hi : ∑ i ∈ range m, F (m+1+i) = ∑ i ∈ range m, (m-1-i+1) := by
    apply sum_congr rfl; intro i hi
    have := mem_range.mp hi
    dsimp [F]; omega
  rw [lo, hi, sum_add_distrib, sum_range_reflect (fun j => j), sum_range_succ]
  have hsum := sum_range_id_mul_two m
  simp only [sum_const, card_range, Nat.nsmul_eq_mul, mul_one]
  cases m with
  | zero => simp
  | succ j =>
    rw [Nat.succ_sub_one] at hsum
    nlinarith only [hsum]

private theorem sum_reflection (m : ℕ) (t : ZMod (2*m+1)) :
    ∑ x, arc (x - (t-x)) = m*(m+1) := by
  have inv : (2 : ZMod (2*m+1))*((m : ZMod (2*m+1))+1) = 1 := by
    have zero := ZMod.natCast_self (2*m+1)
    push_cast at zero
    linear_combination zero
  let e : Perm (ZMod (2*m+1)) :=
    { toFun := fun x => 2*x-t
      invFun := fun y => ((m : ZMod (2*m+1))+1)*(y+t)
      left_inv := by intro x; linear_combination x*inv
      right_inv := by intro x; linear_combination (x+t)*inv }
  calc
    _ = ∑ x, arc (e x) := by
      apply sum_congr rfl; intro x _
      congr 1; change x-(t-x) = 2*x-t; ring
    _ = _ := (Equiv.sum_comp e arc).trans (sum_arc m)

/-- Odd identity words made of near-reflections must account for every point
of the circle, even when different letters approximate different reflections. -/
theorem odd_identity_lower (m E : ℕ) (w : List (Perm (ZMod (2*m+1))))
    (near : ∀ s ∈ w, ∃ t, ∑ x, arc (s x - (t-x)) ≤ E)
    (odd : Odd w.length) (identity : w.prod = 1) : m*(m+1) ≤ w.length*E := by
  obtain ⟨t, h⟩ := word_error w near
  rw [identity, odd.neg_one_pow] at h
  simpa only [Equiv.Perm.one_apply, neg_one_mul, neg_add_eq_sub, sum_reflection] using h

def reflection {n : ℕ} (t : ZMod n) : Perm (ZMod n) where
  toFun x := t-x
  invFun x := t-x
  left_inv x := sub_sub_cancel t x
  right_inv x := sub_sub_cancel t x

def localCycle (n : ℕ) : Perm (ZMod n) := swap (-1) 0 * swap 0 1

private theorem swap_cost {n : ℕ} [NeZero n] (i j : ZMod n) :
    ∑ x, arc (swap i j x - x) ≤ arc (j-i) + arc (i-j) := by
  by_cases same : i = j
  · subst j; simp [arc, ZMod.valMinAbs_zero]
  calc
    _ = ∑ x ∈ ({i,j} : Finset (ZMod n)), arc (swap i j x - x) := by
      symm
      apply sum_subset (subset_univ _)
      intro x _ away
      simp only [mem_insert, mem_singleton, not_or] at away
      simp [swap_apply_of_ne_of_ne away.1 away.2, arc, ZMod.valMinAbs_zero]
    _ ≤ arc (j-i) + arc (i-j) := by simp [same]

private theorem prod_cost {n : ℕ} [NeZero n] (p q : Perm (ZMod n)) :
    ∑ x, arc ((p*q) x-x) ≤ (∑ x, arc (p x-x)) + ∑ x, arc (q x-x) := by
  calc
    _ ≤ ∑ x, (arc (p (q x)-q x) + arc (q x-x)) := by
      apply sum_le_sum; intro x _
      simpa only [sub_add_sub_cancel, Equiv.Perm.mul_apply] using
        arc_triangle (p (q x)-q x) (q x-x)
    _ = _ := by rw [sum_add_distrib, Equiv.sum_comp q (fun x => arc (p x-x))]

def letters (n : ℕ) : Set (Perm (ZMod n)) :=
  {reflection 0, reflection 1, localCycle n * reflection 0}

/-- Concrete bound for the three specified permutations, for every odd degree
at least five. At degrees congruent to one mod four they generate `A_n`. -/
theorem three_letter_bound (m : ℕ) (hm : 2 ≤ m) (w : List (Perm (ZMod (2*m+1))))
    (allowed : ∀ s ∈ w, s ∈ letters (2*m+1)) (odd : Odd w.length) (identity : w.prod = 1) :
    m*(m+1) ≤ w.length*4 := by
  apply odd_identity_lower m 4 w _ odd identity
  intro s hs
  rcases allowed s hs with e | e | e
  · subst s; exact ⟨0, by simp [reflection, arc, ZMod.valMinAbs_zero]⟩
  · subst s; exact ⟨1, by simp [reflection, arc, ZMod.valMinAbs_zero]⟩
  · change s = localCycle (2*m+1) * reflection 0 at e
    subst s
    refine ⟨0, ?_⟩
    have a1 : arc (1 : ZMod (2*m+1)) = 1 := by
      have half : 1 ≤ (2*m+1)/2 := by omega
      simpa [arc] using congrArg Int.natAbs (ZMod.valMinAbs_natCast_of_le_half half)
    let b := localCycle (2*m+1)
    change ∑ x, arc (b (reflection 0 x) - reflection 0 x) ≤ 4
    rw [Equiv.sum_comp (reflection (n := 2*m+1) 0) (fun x => arc (b x-x))]
    apply (prod_cost _ _).trans
    have a := swap_cost (-1 : ZMod (2*m+1)) 0
    have c := swap_cost (0 : ZMod (2*m+1)) 1
    simp only [zero_sub, sub_zero, neg_neg, arc_neg, a1] at a c
    exact Nat.add_le_add a c

end BabaiSeressOddReflections

#print axioms BabaiSeressOddReflections.odd_identity_lower
#print axioms BabaiSeressOddReflections.three_letter_bound
