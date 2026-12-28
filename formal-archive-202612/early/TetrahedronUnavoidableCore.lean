import Std.Tactic

/-!
# 普通四面体候选中必现的六个锚点

依据 A. Razborov, *On Turan's (3,4)-problem with forbidden configurations*，
定理 4.2，https://arxiv.org/pdf/1210.4605 。取定理的补超图：M 有三对点
01、23、45，三部循环，所有横贯三元组和所有 ii(i+1) 三元组成边（部指标模三）。
它共 14 条边，每一对不同顶点至少在一条边内。该已发表定理给同时无四面体、
无诱导 M 的简单三元超图的渐近边密度上界 0.5443。这里把文献定理作外部输入。

## 一个可量化的普遍测试

任一有限带权无四面体 H，若其独立有放回三点边概率 p≥5/9，则独立抽六点得到
诱导 M（不计标号）的概率 τ 超过 2.3·10⁻¹³。证明：独立抽 172 个带权顶点，
以抽样位置为新点构造简单超图，按原图判边，重复原点的三元组不是边。
该新图的独立抽点密度期望为 (171·170/172²)p。若无诱导 M，则其密度≤0.5443：
均匀吹胀不会新生 M，因为 M 的任意一对点同属某条边，从而一份诱导 M 在
吹胀类型上必单射。可直接应用文献的渐近界。其余样本的密度至多 3/4，
由每四点最多三张面并取平均。并集界给出现 M 的概率至多 choose(172,6)τ。
代入得到

   τ ≥ ((171·170/172²)(5/9)-5443/10000) /
       ((3/4-5443/10000) choose(172,6)) > 23/10¹⁴。

## 任一份实际锚点的共度约束

每个外部根 v 对六个锚点的 15 对给出普通链接图 G；v 也可取某个锚点，
重复点仍按无边处理。G 在 M 的 14 条边上不得成三角。设 x 为 G 包含的
三个同部对的数目，y 为 G 包含的跨部对的数目，则 y≤8 且 x+y≤9。
事实上 8 个横贯三元组都必须遗漏一对，每个跨部缺对恰覆盖两个横贯三元组。
在 y=8 时，四个缺对相当于用四条不交的棱覆盖三维立方体的八个顶点。
有九种可能；对每一种，至多一个同部对可以选中。x=3 时三个循环部对的
块都必须漏至少两对，故 y≤6。由此即得两式，后面的整数枚举也检验所有情况。

令 X 为三个同部锚点对的实际共度之和，Y 为十二个跨部锚点对的实际共度之和。
它们分别等于 E_v x、E_v y。三个共同邻集记为 V_i=N(a_i,b_i)。
对每一份诱导 M，均有 Y≤8、X+Y≤9，而且

    Pr_v[v 没有恰好落入一个 V_i] ≤ (8-Y)+(9-X-Y)。

理由是当两个非负整数亏损同时为零时 x=1。两个亏损的期望还控制 v 不属于
九种 (x,y)=(1,8) 链接的概率。若 Y=8、X=1，三个 V_i 在正权支撑上构成划分，
其各自的质量就是本部锚点对的共度。此条件对未标号的 M 也有意义，因为 M
内部共度为 2 的三对正好是 01、23、45，其余各对在 M 内共度为 3。
在有限有放回模型中，六个锚点自身作为根时各有 x=1、y=6。若它们的总质量为 w，
则 Y≤8-2w 和 X+Y≤9-2w。精确取等的讨论适用于锚点自身质量消失的极限。

普遍必现的是 M 本身。目前没有证明每个潜在反例都含有两个亏损足够小的一份 M；
也没有证明由该划分本身就能控制三个普通顶点之间的全部三元边。

## 在所有平衡嵌套参照中寻找近乎取等的锚点

把一个任意实际 H 与任意平衡嵌套等号参照耦合，ε 是参照有边而实际缺失的概率。
设整数 n≥4 且 144n²ε<1，则实际图中有一份诱导 M 满足

    (8-Y)+(9-X-Y) ≤ 16/n + 144nε/(1-144n²ε)。

这个充分条件不要求实际权重最优，对参照形状也没有依赖。证明：将每部均匀
秩分为 n 个等长区间，f 为递减自转置函数。区间内的本质振幅之和≤1，故
振幅大于 2/n 的区间不超过 n/2 个。还有至多一个区间 I 使 I×I 上的跨部
方向不恒定；若在 I 内出现两个方向，则每个更靠后的区间均只可能是反向。
至少 n/2-1≥n/4 个好区间同时满足这两个要求。

均匀取一个好区间，每部各自在其上独立抽两个位置，按给定耦合抽实际点。
六个参照位置诱导 M，方向反转时重命名三部即可。记 Δ_i 为任一锚点对的
条件漏边概率（第三个点仍在全空间按原耦合独立抽取）。在六个抽样位置中
随机取三个不同下标并排列，其部标签概率至多是三个独立均匀部标签的 9/5 倍：
无放回的分母为 6·5·4，分子至多 2³。在部标签给定后，三个秩位于共同
好区间的抽样密度至多 4n² 倍。故六位置上参照面缺失数的期望≤20(9/5)4n²ε
=144n²ε。若没有缺失，六点必互异，并且不能增加任何面：每个缺面已有一个
锚点与它的三对都成面，增加即形成四面体。这些成功样本都是诱导 M。

同理随机取两个不同下标，部标签密度比≤6/5，秩密度比≤4n。故全体十五对的
EΣΔ_i≤72nε。在成功样本中可选一个使 ΣΔ_i≤72nε/(1-144n²ε)（有限实际图
可等价地对最终的 X,Y 直接取条件期望）。参照同部共度≥1/3，跨部共度≥(2-2/n)/3，
由 TetrahedronCommonLinks 的共同入邻公式即得。实际每对共度至少是参照值减
Δ_i。因此 17-X-2Y≤16/n+2ΣΔ_i，得到所需估计。取 n 与 ε^(-1/2) 同阶、
比例常数小于 1/12，则该亏损及不服从九种表的根质量均为 O(√ε)。

该判据可在原图上直接找锚点并计算 X,Y。单靠少数专门添加的锚点很难控制
整个图：对任一无四面体图可加小质量的六个 M 顶点，让每个原顶点对锚点的链接
为 (1,8) 型，所有含一个锚点、两个原顶点的面留空。这仍无四面体，锚点亏损
随添加的总质量趋零，但锚点的顶点度也趋零。权重最优性可排除这一添点方式。
-/
namespace TetrahedronUnavoidableCore

private def pairs : List (Nat × Nat) :=
  (List.range 6).flatMap fun i =>
    ((List.range 6).filter (i < ·)).map fun j => (i,j)

private def triangles : List (Nat × Nat × Nat) :=
  (List.range 6).flatMap fun i => (List.range 6).flatMap fun j =>
    (List.range 6).flatMap fun k => if i<j ∧ j<k then [(i,j,k)] else []

private def oldEdge (i j k : Nat) : Bool :=
  let a := i/2
  let b := j/2
  let c := k/2
  (a != b && b != c) || (a == b && c == (a+1)%3) || (b == c && a == (b+1)%3)

private def forbidden : List Nat :=
  (triangles.filter fun (i,j,k) => oldEdge i j k).map fun (i,j,k) =>
    ((1 <<< pairs.idxOf (i,j)) ||| (1 <<< pairs.idxOf (i,k)) ||| (1 <<< pairs.idxOf (j,k)))

-- The three cross-part matrices use four bits each, rows in the source part.
-- For a chosen same-part pair to be allowed, its two rows share no column.
private def freePair (a : Nat) := ((a &&& (a >>> 2) &&& 3) == 0).toNat
private def weight (a : Nat) :=
  (a.testBit 0).toNat + (a.testBit 1).toNat + (a.testBit 2).toNat + (a.testBit 3).toNat

-- The rows of the Boolean matrix product A*B; transpose to read the C*A coordinates.
private def reach (r b : Nat) :=
  (if r.testBit 0 then b &&& 3 else 0) ||| (if r.testBit 1 then b >>> 2 else 0)
private def blocked (a b : Nat) :=
  let u := reach (a &&& 3) b
  let v := reach (a >>> 2) b
  (u &&& 1) + 2*(v &&& 1) + 4*((u >>> 1) &&& 1) + 8*((v >>> 1) &&& 1)

private abbrev Totals := Nat × Nat × Nat
private def extend (a b : Nat) (t : Totals) : Totals := Id.run do
  let ban := blocked a b
  let f := freePair a + freePair b
  let d := weight a + weight b
  return (List.range 16).foldl (fun (violations, count, tight) c =>
    if ban &&& c != 0 then (violations,count,tight) else
      let s := f + freePair c
      let y := d + weight c
      (violations + (decide (y>8 ∨ s+y>9)).toNat, count + 2^s,
       tight + (if y=8 then s else 0))) t

private def row (a : Nat) : Totals := (List.range 16).foldl (fun t b => extend a b t) (0,0,0)
private def total := (List.range 16).foldl (fun (a,b,c) i =>
  let (x,y,z) := row i
  (a+x,b+y,c+z)) (0,0,0)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem anchor_counts : forbidden.length = 14 ∧ total = (0,8198,9) := by decide

theorem pair_indices : pairs.all (fun (i,j) => pairs.idxOf (i,j) == (11*i-i*i)/2+j-i-1) = true := by decide

theorem exact_sampling_bound :
    32927096748 * 720 = 172*171*170*169*168*167 ∧
    10^14 * (171*170*5*10000-5443*172^2*9) >
      23*(7500-5443)*32927096748*172^2*9 := by decide

end TetrahedronUnavoidableCore
