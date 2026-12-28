import Std.Tactic

/-!
# Erdős 712 · 四面体问题的单侧结构条件

这里给出组合证明。Lean 声明核验其中的中位数判据、四点冲突、整数计数不等式和六类参照的有限表。

## 参照超图及其密度

三个大部按模 3 循环编号。每部有 q 个等大的层，每层 m 个顶点，记 L=qm。
在相邻大部之间，从 i 部的第 s 层指向 i+1 部的第 t 层当且仅当 s+t<q，
其余跨部顶点对取反向，同部没有方向。层号从 0 开始。参照图 T 的边为跨越至少
两个大部、且其中没有一个顶点同时指向另外两点的三元组。每个顶点恰好指向 L 个顶点。

T 无四面体。四点中有三个同部时，这三点不成边。按 2+1+1 分布时有五条有向边，
必有顶点指向至少两点。按 2+2 分布时，若没有这样的顶点，四条有向边必组成有向四环；
但同一侧两点在另一侧的出邻集按包含关系排列，排除了四环。

每个非同部的缺边都有唯一一个同时指向另两点的中心。因此
e(T)=C(3L,3)-3C(L,3)-3L C(L,2)=L³+3L C(L,2)。
当 q=2 时，随机有放回抽取两个顶点标签，在均衡吹胀极限中，共度的三个取值
1/3、1/2、2/3 的概率依次为 1/6、1/3、1/2，方差为 5/324。

## 任意无四面体超图的有限不等式

给同一顶点集上的任意无四面体三元超图 H 任选上述等分和层号。
指定边集合 P 由双点同层且该层指向第三点的全部三元组构成。
于是 |P|=3q C(m,2)L。设 M 是 P 中在 H 缺失的边数，G=3q C(L,2)。则

    e(H) ≤ e(T) + G + √(2G(L-1)M).

证明分成两个双计数。

1. 设 I 是 H 中三个顶点同一大部的边数，B 是 T 中按 2+1 分布而在 H 中缺失的边数。
   固定一条同部边，按层号给三点排序。中间点指向的每一个外部点 z，都使包含 z 和
   这三点中任意两点的三元组成为 T 的边。原因是对固定 z，三个方向按层号单调，
   中间点指向 z 等价于至少两点指向 z。共有 L 个这样的 z。H 无四面体，因此
   对每个 z 至少损失一条按 2+1 分布的边。反过来，一条损失的边确定了同部二点，
   至多有 L-2 个第三点可与它们组成同部边。因此 LI≤(L-2)B（L≥2），特别地 I≤B。

2. 设 A 是 H 比 T 多出的非同部边数。按唯一中心的层和另外两点组成的无序对分组。
   后两点必须在该层的 L 个出邻点中，故有 G 个组，含空组。记各组大小为 a。
   同组的两个中心 w,w' 和固定的另两点 u,v 给出四点；uvw、uvw' 均在 H 中。
   两条指定边 ww'u、ww'v 至少有一条在 H 中缺失。一条缺失的指定边确定了中心对
   和一个出邻点，另一个出邻点至多有 L-1 种选择。因此 Σ C(a,2)≤(L-1)M。
   Cauchy 不等式给出 A²≤GΣa²≤G[A+2(L-1)M]，从而 A≤G+√(2G(L-1)M)。
   合并 e(H)-e(T)≤I+A-B≤A 即得。用到的碰撞计数在代码中按有序中心对计数。

## 归一化及反例所需的缺失量

对 m≥2 令 ρ=M/|P|，p*=6e(H)/(3L)³。将 G 和 |P| 代入上式即得

    p* ≤ 5/9 + 1/(3m) + √(2ρ)/3.

这里 e(T) 的归一化密度为 5/9-1/(3L)。开方项的精确系数还含有
(1-1/L)√(1-1/m)，上式将它放宽为 1。通常使用的 e(H)/C(3L,3) 与 p* 的差趋于零。
若 m 趋于无穷而极限边密度达到 5/9+δ，δ>0，则对每一列这样的划分都有
liminf ρ≥9δ²/2。q 可以随顶点数增长。对固定 q=2，指定边只占所有三元组的渐近 1/6；
假设只限制指定边的删除，其他三元组可以任意改变，只要 H 仍然无四面体。

## 六个等大层的两个有限结论

当 q=2，每个大部含两层，称第一大部的层为 0、1，另两部依次为 2、3 和 4、5。

* 若固定所有至多含第一大部一个顶点的三元组，允许任意改写其余三元组，
  则 e(H)≤e(T)=20m³-6m²，m≥1。前述内部边计数给出 2mI≤(2m-2)B。
  对第一大部的每一对顶点 x,y，设 A_xy 是它们在外部增加的邻点数，B_xy 是
  损失的旧外部邻点数。一个新增邻点 z 所在层最多贡献一个顶点，因为两个这样的顶点
  和 x,y 会构成四面体。每个新增层还排除一个完整的旧邻层，不同新增层排除的层不同。
  对层对 00，新增层 4、5 分别排除 3、2；对 01，新增层 4 排除 2；
  对 11，新增层 3、4 分别排除 5、2。表中用到的含一个第一大部顶点的边均已固定。
  因此 m A_xy≤B_xy。对各对求和，再加上同部边计数，即有 I+Σ A_xy≤B。

* 允许在全图任意改写。记 A⁺、A⁻ 为相对 T 新增和删除的边数，Δ⁺ 为任一顶点对上
  新增边的最大数。则 5m A⁺≤9 Δ⁺ A⁻。下方 charge 表为每个新增边类型分配五个整数单位，
  正权重只给与这三层不同、且能补全三个旧面的第四层。每个这样的层有 m 个具体顶点，
  所以一条新增边产生 5m 个加权见证。每个见证至少有一个旧面被删除，向一个这样的面计费。
  对旧面 ijk，沿 ij 收到的费用至多是 Δ⁺ 乘 capacity i j k；另外两对同理。
  三个容量之和不超过 9。因此 Δ⁺≤5m/9 时边数不会超过参照图。
  这个结论与单侧指定边条件分别约束新增边和删除边。

连续层参照也能通过此判据。在每部取均匀实数层号 [0,1] 并以两层号之和小于 1
决定正向，再把每部等分为 q 段。每个中心层在其 q 个离散出邻层中，只在后继部的
边界段 s+t=q-1 上会误判。在该段内用三个独立均匀 [0,1] 的小数部分 U,V,W，
指定边缺失当且仅当 U+W≥1 且 V+W≥1，概率为 ∫₀¹ w² dw=1/3。
因此该连续参照的 ρ=1/(3q)，可以令 q 增大。上述条件尚不能从一般方差区间推出。

## 任意层数、每个部对只固定一种双点面

现在用三部各占 1/3、总出度恒为 1/3 的无原子嵌套参照 T，可有连续层。
对任意无四面体 H，在两个 i 部点、一个 j 部点的条件分布下，以 g_iij、l_iij
记相对 T 的新增、缺失概率；g_R 为取三个不同部时的新增概率。每个无序部对均有

  g_iij² ≤ 2l_jji，   g_jji² ≤ 2l_iij。

固定 i 部两点 x,y。新增的 j 部邻点 z 原先必同时指向 x、y，否则 xyz 本为
旧面。若有两个这样的 z,z'，则 xzz'、yzz' 都是旧面：z,z' 同部，而 x、y
均未同时指向二点。为了避免四面体，至少缺一。对 x,y 的新增邻域质量平方
积分，先用并集界，再用 Jensen 即得。对横贯新增面按唯一出叉中心 i 划分，
条件概率 g_R,i 也满足 g_R,i²≤l_iij+l_iik。因为固定 j、k 部两点 y,z 后，
两个新增中心 x,x' 均指向 y,z，令 xx'y、xx'z 都为旧面，其中必须缺一。

对每个部内新增面仍用中位层：它在部外有质量 1/3 的点可同时补成三个旧面，
每个这样的四点中至少缺一个双点旧面。逆向计数，一个缺面固定了同部二点，
可用的第三个同部点的总质量也是 1/3。于是总的部内新增概率不超过双点
旧面的总缺失概率（用全体三元组的实际权重）。因此

  p(H) ≤ 5/9 + (2/9)g_R
          + (1/9) Σ_{i<j} min(g_iij+√(2l_iij), g_jji+√(2l_jji))。

特别地，若 H 的横贯面都在 T 内、每个无序部对至少有一种双点面与 T 相同，
就有 p(H)≤5/9。允许三部内部全部任意修改，每个部对未固定的另一种双点面
也可逐三元组修改。只在某一部出现至少两个点时才修改的情形是推论。
同一估计也适用于各被固定类型的误差趋于零的图列。选择参照仍是额外条件。
-/

namespace TetrahedronProtectedPairs

private theorem young (a b : Nat) : 2*a*b ≤ a*a + b*b := by
  by_cases h : a ≤ b
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    grind
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ a by omega)
    grind

private def squares : List Nat → Nat
  | [] => 0
  | x :: xs => x*x + squares xs

private theorem cross_bound (a : Nat) (xs : List Nat) :
    2*a*xs.sum ≤ xs.length*(a*a) + squares xs := by
  induction xs with
  | nil => simp [squares]
  | cons x xs ih =>
    have h := young a x
    simp only [List.sum_cons, List.length_cons, squares]
    grind

private theorem cauchy (xs : List Nat) : xs.sum*xs.sum ≤ xs.length*squares xs := by
  induction xs with
  | nil => simp [squares]
  | cons x xs ih =>
    have h := cross_bound x xs
    simp only [List.sum_cons, List.length_cons, squares]
    grind

/-- Ordered collisions of two distinct additions having the same two arms
and center cell. If a group has a additions, it contributes a*(a-1). -/
def collisions : List Nat → Nat
  | [] => 0
  | x :: xs => x*(x-1) + collisions xs

private theorem sum_square_eq (xs : List Nat) : squares xs = collisions xs + xs.sum := by
  induction xs with
  | nil => simp [squares, collisions]
  | cons x xs ih =>
    cases x with
    | zero => simp [squares, collisions, ih]
    | succ k => simp only [squares, collisions, List.sum_cons, ih, Nat.add_one_sub_one]; grind

/-- The integer form of the collision estimate. The geometric double count
in the accompanying proof gives hbound with budget = 2*(L-1)*M. -/
theorem collision_bound (groups : List Nat) (budget : Nat)
    (hbound : collisions groups ≤ budget) :
    groups.sum*groups.sum ≤ groups.length*(budget + groups.sum) := by
  have h := cauchy groups
  rw [sum_square_eq] at h
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (by omega))

theorem excess_requires_collisions (groups : List Nat) (excess budget : Nat)
    (hcount : groups.length + excess ≤ groups.sum) (hbudget : collisions groups ≤ budget) :
    excess*excess ≤ groups.length*budget := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hcount
  have h := collision_bound groups budget hbudget
  rw [hr] at h
  grind

private def outTo (forward : Bool) (i z q : Nat) : Bool :=
  if forward then decide (i+z<q) else decide (q≤i+z)

/-- A fourth vertex witnesses an internal triple exactly when the middle
level points to it. The three arguments may have equal levels. -/
theorem median_witness (forward : Bool) (i j k z q : Nat) (hij : i≤j) (hjk : j≤k) :
    let a := outTo forward i z q
    let b := outTo forward j z q
    let c := outTo forward k z q
    ((a || b) && (a || c) && (b || c)) = b := by
  apply Bool.eq_iff_iff.mpr
  cases forward <;> simp [outTo] <;> omega

/-- The two additions use the same arms. A tetrahedron-free graph must
omit at least one of the two protected triples. -/
theorem collision_forces_loss (p q r s : Prop)
    (noFour : ¬(p ∧ q ∧ r ∧ s)) (hp : p) (hq : q) : ¬r ∨ ¬s := by
  by_cases hr : r
  · exact Or.inr fun hs => noFour ⟨hp,hq,hr,hs⟩
  · exact Or.inl hr

theorem one_part_budget (m inside outside loss : Nat) (hm : 0 < m)
    (h₁ : 2*m*inside + 2*loss ≤ 2*m*loss) (h₂ : m*outside ≤ loss) :
    inside + outside ≤ loss := by
  apply Nat.le_of_mul_le_mul_left (c := 2*m) _ (by omega)
  have h := Nat.mul_le_mul_left 2 h₂
  grind

abbrev Label := Fin 6

private def arrow (i j : Label) : Bool :=
  i.val / 2 != j.val / 2 &&
    (if (i.val / 2 + 1) % 3 == j.val / 2
     then decide (i.val%2 + j.val%2 < 2) else decide (2 ≤ i.val%2 + j.val%2))

private def edge (i j k : Label) : Bool :=
  !(i.val/2 == j.val/2 && i.val/2 == k.val/2) &&
    !((arrow i j && arrow i k) || (arrow j i && arrow j k) || (arrow k i && arrow k j))

private def labels : List Label := [0,1,2,3,4,5]

private def commonCount (i j : Label) := (labels.filter (edge i j)).length

theorem reference_moments :
    (labels.flatMap fun i => labels.map fun j => commonCount i j).sum = 120 ∧
    (labels.flatMap fun i => labels.map fun j => (commonCount i j)^2).sum = 420 := by
  decide

/-- In the first main part, a newly used external cell z rules out the
entire indicated old cell. These cells are distinct for different z. -/
private def displaced (i j z : Label) : Label :=
  if i == 0 && j == 0 then (if z == 4 then 3 else 2)
  else if i == 1 && j == 1 then (if z == 3 then 5 else 2)
  else 2

theorem one_part_blocker_table : ∀ i j z : Label, i.val < 2 → j.val < 2 →
    2 ≤ z.val → edge i j z = false →
    let w := displaced i j z
    2 ≤ w.val ∧ edge i j w = true ∧ edge i z z = true ∧ edge j z z = true ∧
      edge i z w = true ∧ edge j z w = true := by decide

theorem distinct_blockers : ∀ i j z u : Label, i.val < 2 → j.val < 2 →
    2 ≤ z.val → 2 ≤ u.val → edge i j z = false → edge i j u = false →
    displaced i j z = displaced i j u → z = u := by decide

/-- Five integer units of charge for each new edge type, allocated among
fourth-vertex cells that are distinct from all three of its own labels. -/
private def sortedWeight (a b c l : Nat) : Nat :=
  match a,b,c with
  | 0, 0, 0 => if l == 2 then 5 else 0
  | 0, 0, 1 => if l == 2 then 1 else if l == 3 then 4 else 0
  | 0, 0, 4 => if l == 2 then 3 else if l == 3 then 2 else 0
  | 0, 0, 5 => if l == 2 then 5 else 0
  | 0, 1, 1 => if l == 2 then 1 else if l == 5 then 4 else 0
  | 0, 1, 4 => if l == 2 then 1 else if l == 5 then 4 else 0
  | 0, 2, 2 => if l == 4 then 3 else if l == 5 then 2 else 0
  | 0, 2, 3 => if l == 1 then 3 else if l == 4 then 2 else 0
  | 0, 3, 3 => if l == 1 then 5 else 0
  | 0, 3, 5 => if l == 1 then 3 else if l == 4 then 2 else 0
  | 1, 1, 1 => if l == 2 then 5 else 0
  | 1, 1, 3 => if l == 2 then 2 else if l == 5 then 3 else 0
  | 1, 1, 4 => if l == 5 then 5 else 0
  | 1, 2, 2 => if l == 4 then 5 else 0
  | 1, 2, 5 => if l == 0 then 2 else if l == 3 then 3 else 0
  | 1, 3, 4 => if l == 2 then 2 else if l == 5 then 3 else 0
  | 1, 5, 5 => if l == 0 then 2 else if l == 3 then 3 else 0
  | 2, 2, 2 => if l == 4 then 5 else 0
  | 2, 2, 3 => if l == 5 then 5 else 0
  | 2, 3, 3 => if l == 1 then 4 else if l == 4 then 1 else 0
  | 2, 4, 4 => if l == 0 then 3 else if l == 1 then 2 else 0
  | 2, 4, 5 => if l == 0 then 2 else if l == 3 then 3 else 0
  | 2, 5, 5 => if l == 0 then 1 else if l == 3 then 4 else 0
  | 3, 3, 3 => if l == 1 then 5 else 0
  | 3, 3, 5 => if l == 1 then 3 else if l == 4 then 2 else 0
  | 3, 4, 4 => if l == 0 then 5 else 0
  | 4, 4, 4 => if l == 0 then 5 else 0
  | 4, 4, 5 => if l == 0 then 1 else if l == 1 then 4 else 0
  | 4, 5, 5 => if l == 0 then 3 else if l == 3 then 2 else 0
  | 5, 5, 5 => if l == 0 then 5 else 0
  | _, _, _ => 0

private def charge (x y z l : Label) : Nat :=
  let a := min x.val (min y.val z.val)
  let c := max x.val (max y.val z.val)
  sortedWeight a (x.val+y.val+z.val-a-c) c l.val

private def capacity (x y l : Label) : Nat :=
  labels.foldl (fun n z => max n (charge x y z l)) 0

set_option maxRecDepth 10000 in
theorem five_units : ∀ i j k : Label, edge i j k = false →
    (labels.map (charge i j k)).sum = 5 := by decide

set_option maxRecDepth 10000 in
theorem positive_charge_is_witness : ∀ i j k l : Label, 0 < charge i j k l →
    l ≠ i ∧ l ≠ j ∧ l ≠ k ∧ edge i j l = true ∧ edge i k l = true ∧
      edge j k l = true := by decide

set_option maxRecDepth 10000 in
theorem nine_unit_capacity : ∀ i j k : Label, edge i j k = true →
    capacity i j k + capacity i k j + capacity j k i ≤ 9 := by decide

end TetrahedronProtectedPairs
