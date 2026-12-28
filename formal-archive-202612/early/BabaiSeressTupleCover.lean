import Mathlib

/-!
# 用少量置换的有序子词覆盖有限作用

`cover` 的输入是有限个等概率置换。在至多占一半的集合内，每一点经随机
置换后落回该集合的概率至多为 3/4。结论给出一列置换，从指定点出发，每个
目标点都能通过依次使用或跳过其中各项到达。

## 应用于 A_n 的任意生成集 S（书面推导）

取 n ≥ 300，ε = 1/100，L = ⌈2 n^36 log(100 n^12)⌉。Helfgott–Seress 引理 4.2
应用于 S、其逆元与恒等元的并集，给出原词长至多 L 的随机置换。它在有序互异
十二元组上的每个转移概率都在均匀值的 1±ε 倍以内。枚举补充坐标的像可得
相同的低阶边缘估计。令 F 是不动点个数。对 j=1,2,3，E[choose(F,j)] 在
(1±ε)/j! 之间。三阶 Bonferroni 不等式给出 P(F=0) ≥ 1/3−5ε/3 > 0。
固定这样得到的无不动点原词 g。

另取上述分布的 h。对任意两个有序互异六元组 u,v，事件 h⁻¹gh(u)=v 分解成
h(u)=y、h(v)=g(y) 的互斥事件，y 遍历有序互异六元组。两组规定若不一致则
事件为空，否则只是规定至多十二个点的互异像。因此每个转移概率都在使用完全
均匀 h 时对应值的 1±ε 倍以内。这里完全均匀的 h 可以取自 Sym(n)，因为两种群
在至多十二点的指派上有相同均匀概率。

在完全均匀共轭情形，某个输出坐标不可能等于同号输入坐标，等于另一个指定
输入坐标的概率是 1/(n−1)。令 E 为两元组的坐标集相交的事件。共轭分布在 E
上的质量至多 30/(n−1)，均匀六元组在 E 上的质量至多 36/n。两个分布在 E
的补集上的条件分布相同：固定输入各坐标的对称群在所有不交输出上传递。因此
逐行总变差至多 30/(n−1)+36/n。换回短词 h 后至多再增 ε，输出左乘 g⁻¹
保持总变差。总误差小于 1/4。于是 c=g⁻¹h⁻¹gh 把任意起点送进任意大小
至多一半的集合的概率小于 3/4。惰性游走具有有限有理概率，可写成等概率种子。

对 N=(n)_6 个元组取 B=⌈log₂(N+1)⌉。下述 Lean 定理 `cover` 给出 8B 个这样的 c，
一个固定元组到每个元组都有长度至多 8B 的有序子词。逆向再正向连接，任意两
元组间的有符号字长至多 16B。有限六重传递置换群的分类遂给出这些 c 生成 A_n。
每个 c 原字长至多 4L。`BabaiSeressDiameterTransfer.anchored_diameter` 使用上游
原定义证明直径转换。六元组上的短路不控制群元素在其余点的动作，整个群在这些
交换子下的统一多项式直径仍待证明。此处的概率估计与置换群分类用作书面论证。

来源：Helfgott–Seress, *On the diameter of permutation groups*, Lemma 4.2,
https://arxiv.org/html/1109.3550 。Cameron, *Permutation Groups and Transformation
Semigroups*, Theorem 5.1, https://cameroncounts.github.io/web/talks/17marienheide/pg1.pdf 。
-/

namespace BabaiSeressTupleCover

open Finset

variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I] [Nonempty I]

/-- Larger sets will be handled by applying the same bound to their complement. -/
def RowBound (p : I → Equiv.Perm X) : Prop :=
  ∀ A : Finset X, 2 * A.card ≤ Fintype.card X → ∀ x ∈ A,
    4 * (univ.filter (fun i => p i x ∈ A)).card ≤ 3 * Fintype.card I

private theorem overlap (p : I → Equiv.Perm X) (h : RowBound p)
    (A : Finset X) (hs : 2 * A.card ≤ Fintype.card X) :
    ∃ i, 4 * (A ∩ A.map (p i).toEmbedding).card ≤ 3 * A.card := by
  classical
  have count (i : I) :
      (A ∩ A.map (p i).toEmbedding).card = ∑ x ∈ A, (if p i x ∈ A then 1 else 0) := by
    have eq : A ∩ A.map (p i).toEmbedding =
        (A.filter (fun x => p i x ∈ A)).map (p i).toEmbedding := by
      ext y
      simp only [mem_inter, mem_map, mem_filter, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨hy, x, hx, rfl⟩
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hy⟩, rfl⟩
        exact ⟨hy, x, hx, rfl⟩
    rw [eq, card_map, Finset.card_filter]
  have total : ∑ i : I, 4 * (A ∩ A.map (p i).toEmbedding).card ≤
      ∑ _i : I, 3 * A.card := by
    simp_rw [count, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _x ∈ A, 3 * Fintype.card I := by
        apply Finset.sum_le_sum
        intro x hx
        rw [← Finset.mul_sum, ← Finset.card_filter]
        exact h A hs x hx
      _ = _ := by simp [Nat.mul_comm, Nat.mul_left_comm]
  by_contra! bad
  exact (not_lt_of_ge total) (Finset.sum_lt_sum_of_nonempty univ_nonempty
    (fun i _ => bad i))

def enlarge (p : Equiv.Perm X) (A : Finset X) := A ∪ A.map p.toEmbedding

omit [Fintype I] [Nonempty I] in
private theorem step (p : I → Equiv.Perm X)
    (h : ∀ A : Finset X, 2*A.card ≤ Fintype.card X →
      ∃ i, 4*(A ∩ A.map (p i).toEmbedding).card ≤ 3*A.card) (A : Finset X) :
    ∃ i, (2 * A.card ≤ Fintype.card X → 5 * A.card ≤ 4 * (enlarge (p i) A).card) ∧
      (Fintype.card X ≤ 2 * A.card →
        4 * (enlarge (p i) A)ᶜ.card ≤ 3 * Aᶜ.card) := by
  classical
  by_cases hs : 2 * A.card ≤ Fintype.card X
  · obtain ⟨i, hi⟩ := h A hs
    have hu := Finset.card_union_add_card_inter A (A.map (p i).toEmbedding)
    rw [card_map] at hu
    refine ⟨i, fun _ => by unfold enlarge; omega, fun hb => ?_⟩
    rw [Finset.card_compl, Finset.card_compl]
    unfold enlarge
    omega
  · have hc := Finset.card_compl A
    obtain ⟨i, hi⟩ := h Aᶜ (by omega)
    have eq : (enlarge (p i) A)ᶜ = Aᶜ ∩ Aᶜ.map (p i).toEmbedding := by
      ext y
      simp [enlarge, Finset.mem_map_equiv]
    exact ⟨i, fun hh => (hs hh).elim, fun _ => eq ▸ hi⟩

/-- Subword endpoints. The head is the last permutation offered. -/
def endpoints (p : I → Equiv.Perm X) (start : X) : List I → Finset X
  | [] => {start}
  | i :: w => enlarge (p i) (endpoints p start w)

private theorem fourGrow (s : ℕ → ℕ) (N : ℕ) (mono : Monotone s)
    (grow : ∀ k, 2 * s k ≤ N → 5 * s k ≤ 4 * s (k + 1))
    (k : ℕ) (small : 2 * s (k + 4) ≤ N) : 2 * s k ≤ s (k + 4) := by
  have atStep (j : ℕ) (hj : j ≤ k + 4) := grow j (by have := mono hj; omega)
  have a := atStep k (by omega)
  have b := atStep (k+1) (by omega)
  have c := atStep (k+2) (by omega)
  have d := atStep (k+3) (by omega)
  change 5 * s (k+1) ≤ 4 * s (k+2) at b
  change 5 * s (k+2) ≤ 4 * s (k+3) at c
  change 5 * s (k+3) ≤ 4 * s (k+4) at d
  omega

private theorem fourShrink (t : ℕ → ℕ) (dec : ∀ j, 4 * t (j + 1) ≤ 3 * t j)
    (k : ℕ) : 2 * t (k + 4) ≤ t k := by
  have a := dec k
  have b := dec (k+1)
  have c := dec (k+2)
  have d := dec (k+3)
  change 4 * t (k+2) ≤ 3 * t (k+1) at b
  change 4 * t (k+3) ≤ 3 * t (k+2) at c
  change 4 * t (k+4) ≤ 3 * t (k+3) at d
  omega

omit [Fintype I] [Nonempty I] in
/-- The length is at most eight times any B with `card X < 2^B`. -/
theorem cover_of_overlap (p : I → Equiv.Perm X)
    (h : ∀ A : Finset X, 2*A.card ≤ Fintype.card X →
      ∃ i, 4*(A ∩ A.map (p i).toEmbedding).card ≤ 3*A.card) (start : X)
    (B : ℕ) (bits : Fintype.card X < 2 ^ B) :
    ∃ w : List I, w.length ≤ 8 * B ∧ endpoints p start w = univ := by
  classical
  let choose (A : Finset X) := Classical.choose (step p h A)
  let words : ℕ → List I := Nat.rec [] fun _ w => choose (endpoints p start w) :: w
  let s (k : ℕ) := (endpoints p start (words k)).card
  let N := Fintype.card X
  have len (k : ℕ) : (words k).length = k := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg Nat.succ ih
  have mono : Monotone s := monotone_nat_of_le_succ fun k =>
    Finset.card_le_card (Finset.subset_union_left (s₂ := _))
  have cap (k : ℕ) : s k ≤ N := Finset.card_le_univ _
  have grow (k : ℕ) : 2 * s k ≤ N → 5 * s k ≤ 4 * s (k+1) :=
    (Classical.choose_spec (step p h (endpoints p start (words k)))).1
  have shrink (k : ℕ) (hk : N ≤ 2 * s k) :
      4 * (N - s (k+1)) ≤ 3 * (N - s k) := by
    have hh := (Classical.choose_spec (step p h (endpoints p start (words k)))).2 hk
    change 4 * (Fintype.card X - (enlarge (p (choose (endpoints p start (words k))))
      (endpoints p start (words k))).card) ≤ 3 * (Fintype.card X - (endpoints p start (words k)).card)
    simpa only [Finset.card_compl, choose] using hh
  have doubling (b : ℕ) (small : 2 * s (4*b) ≤ N) : 2^b ≤ s (4*b) := by
    induction b with
    | zero => simp [s, words, endpoints]
    | succ b ih =>
      have prev := mono (show 4*b ≤ 4*(b+1) by omega)
      have a := ih (by omega)
      have d := fourGrow s N mono grow (4*b) (by simpa [Nat.mul_succ] using small)
      rw [pow_succ, Nat.mul_succ 4 b]
      omega
  have big : N ≤ 2 * s (4*B) := by
    by_contra! small
    have := doubling B small.le
    have := cap (4*B)
    omega
  let t (j : ℕ) := N - s (4*B+j)
  have dec (j : ℕ) : 4 * t (j+1) ≤ 3 * t j := by
    have hj := mono (show 4*B ≤ 4*B+j by omega)
    exact shrink (4*B+j) (by omega)
  have tailBound (b : ℕ) : 2^b * t (4*b) ≤ t 0 := by
    induction b with
    | zero => simp
    | succ b ih =>
      calc
        2^(b+1) * t (4*(b+1)) = 2^b * (2*t (4*b+4)) := by
          rw [pow_succ, Nat.mul_succ 4 b, Nat.mul_assoc]
        _ ≤ 2^b * t (4*b) := Nat.mul_le_mul_left _ (fourShrink t dec _)
        _ ≤ t 0 := ih
  have doneTail : t (4*B) = 0 := by
    by_contra! positive
    have low : 2^B ≤ 2^B * t (4*B) := Nat.le_mul_of_pos_right _ (by omega)
    have high := tailBound B
    have zeroBound : t 0 ≤ N := Nat.sub_le ..
    omega
  have complete : s (8*B) = N := by
    change N - s (4*B + 4*B) = 0 at doneTail
    rw [show 4*B+4*B = 8*B by omega] at doneTail
    have := cap (8*B)
    omega
  exact ⟨words (8*B), (len _).le, Finset.eq_univ_of_card _ complete⟩

theorem cover (p : I → Equiv.Perm X) (h : RowBound p) (start : X)
    (B : ℕ) (bits : Fintype.card X < 2 ^ B) :
    ∃ w : List I, w.length ≤ 8 * B ∧ endpoints p start w = univ :=
  cover_of_overlap p (overlap p h) start B bits

end BabaiSeressTupleCover

#print axioms BabaiSeressTupleCover.cover
