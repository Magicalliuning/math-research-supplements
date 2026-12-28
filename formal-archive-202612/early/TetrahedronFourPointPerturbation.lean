import Std.Tactic

/-!
# 在精确方差 5/324 处，四点量 Q 可以沿密度亏损的任意有限斜率上升

三个顶点独立抽取，边的概率记为 p。四点所张面的个数为 J，t_j=Pr[J=j]，
q=E D²=E[choose(J,2)]/6，D 为一对顶点的共邻质量。置 Q=q+t₁/3，R=t₂+t₃。
在无四面体图中，4p/3=Q+R/2。已有嵌套等号参照都给出 Q=1/3、R=22/27。

对任意 C>0，存在方差严格等于 5/324 的无四面体十二类加权构造，其 p 从下方
任意接近 5/9，同时 Q>1/3+C(5/9-p)。这一结论排除了在该方差切片上使用任意
固定线性误差的 Q 上界。构造仍满足 p<5/9。下面的计数定理涵盖四点的所有类别
组合，权重可以取实数，用普通有限简单超图吹胀时取整数逼近这些权重。

六个旧标签 0..5 是平衡的三部两层参照，指向后继部的阈值为 [2,1]。
旧偶数、旧奇数、第一组新点 [6,8,11]、第二组新点 [7,9,10] 各有三个标签；
这四组的总权重依次是 (1-s)(1/2+h)、(1-s)(1/2-h)、s(1-z)、sz；
同一组内部等权。含一个新标签的边由 linkBits 指定，含两个新标签的边由
pairBits 指定，三个新标签不成边。相同标签允许代表不同的真实顶点。

精确计数给出以下展开，固定 0<z<1/9，0≤h≤√s 时各余项一致。
p=5/9-(4z/3)sh²-(z²/3)s²+O(s^(5/2))，
Q=1/3-(8z/9)sh²+(z/9-z²/3)s²+O(s^(5/2))，
q=35/108+2h²/27-zs/18+O(s^(3/2))。
在 h=0 处 q-p²-5/324 为负，在 h=√s 处为正，均对充分小的 s>0 成立。
由连续性可选择方差精确等于 5/324 的 h，此时 h²=(3z/4)s+O(s^(3/2))。
代入得到 p=5/9-(4z²/3)s²+O(s^(5/2))，
Q=1/3+(z/9-z²)s²+O(s^(5/2))。先固定 z 再令 s 趋于零，所得比值极限为
1/(12z)-3/4。对给定 C 取 z 足够小即得结论，无须余项关于 z 一致。

## 可区分该扰动和驻定反例的条件

以 d(u) 记 u 的顶点度（再抽两个独立顶点）。保持 h,z 固定对 s 求偏导，
有 ∂p/∂s=3(E[d|新]-E[d|旧])，因为三个独立位置都可微分。由已核验的
多项式系数，在上述固定方差的点上 E[d|旧]-E[d|新]=(5z²/9)s+O_z(s^(3/2))。
求偏导时 h 保持固定，随后才代入 h²=(3z/4)s+O_z(s^(3/2))。
因此这些图虽能绕过 Q 上界，按新旧标签测试即可检出顶点度不驻定。

这个信号的无条件平方平均较小。旧参照每个根在所有 h 上的度都是 5/9：
每个点的入、出邻质量都是 1/3，排除同部二点、根为出星中心、以及另两点
之一为出星中心，三个扣项分别为 1/9、1/9、2/9。对一个旧根在 h=0 时
另取一旧一新，其边概率对两种新组分别都是 10/18。故沿该曲线旧根的
d=5/9+O(sh+s²)。对任一新根，在旧偶/偶、偶/奇、奇/奇的九个等权
有序位置对中，边数分别为 (5,5,5) 或 (4,6,4)，对 h 无一次项，
故 d=5/9+O(h²+s)。下面的 rooted_counts 检查这两张表。因此 Var(d)=O_z(s³)。
进一步，对任意固定的 C,K>0，仍有这些同方差构造满足
Q>1/3+C(5/9-p)+K Var(d)。这给出了用度方差作线性修正的障碍。

## 与任意平衡、正则、嵌套参照的单侧编辑距离

设 T 是 TetrahedronCommonLinks 文件中的任意层数参照，归一化出、入度均为 1/3。
固定 T 的一条边 xyz，令 β 为第四点恰使四点张两张面的概率。则 β≤1/3。
证明如下。记 I_x={w:w→x}。四点在已有边 xyz 外不再张面，当且仅当
w 同时指向 x,y,z。事实上 w 在四点内没有关联面时，若无入弧，因 xyz 跨部，
同部有同伴便可借一个外部点得到关联面，故 w 指向全部旧点。若 w 有入邻点，
则该入邻点在其部没有同伴，否则该同伴、入邻点和 w 成面；选一个指向
其他入邻点的入邻点（至多两个，必在不同部），它也必须指向 w 的所有同伴
和出邻点，否则出现与 w 关联的面。此点将同时指向另两个旧点，与 xyz 成面矛盾。
写 n 为第四点包含于几个 I 集合中，用 D(x,y)=2/3-μ(I_x∩I_y)
及其两次轮换式。超出 xyz 的另外面数只有 0,1,2；其均值为三个 D 的和。
所以 β 等于三个两两交的质量之和减两倍三重交，即 Pr[n≥2]。
若三根分布于三部，三对交的部内长度为三个层值 U_x,U_y,U_z 的相邻有向
差的正部（沿循环），总和为最大值减最小值，至多 1。若 x,y 同部，
令 Δ=|U_x-U_y|。它们在另外两部的共同入邻部内长度合计 1-Δ。
其余可计入 n≥2 的点要位于 I_x、I_y 的对称差，并指向 z；z 所在部
无此点，剩下那一部的对称差长度为 Δ。两种情况除以 3 均得所求。

任取 T 的子图 F，允许任意相关的删边。按每个四点样本，设原有 j 个面，
删除 k 个。给每个删面的 6Q 得分变化分摊上界：j=2 时为 +1，
j=1 或 3 时为 -1/2。枚举 j,k 的证明见 deletion_charge。
对每个删去的面平均，分摊上界不超过 β-(1-β)/2≤0。由此 Q(F)≤Q(T)=1/3。
这一结论允许不同参照位置的耦合、任意细分和独立极限取样。
在任意共同顶点概率空间，对无四面体 H 和参照 T 先取 F=H∩T，再加回
H 中超出 T 的边。每改变一面至多使 6Q 增加 2，故
Pr[H 有边而 T 缺失] ≥ (3/4)(Q(H)-1/3)。
前面的同方差图因此对所有这类参照都排除了以固定倍数的边密度亏损
控制单侧编辑距离，层数可以无限增长。这一结论未涉及其他可能的等号族。

下面用 Lean 内核检查 35 个组多重集的面数表及上述三项展开的系数；
连续性、极限和吹胀的论证写在这一注释中。
-/

namespace TetrahedronFourPointPerturbation

private def linkBits := [203638,701038,963756,1635482,1659734,1664403]
private def pairBits := [9,52,27,54,41,45,17,19,37,25,45,3,19,27,27,5,22,13,9,13,12]
private def groups := [[0,2,4],[1,3,5],[6,8,11],[7,9,10]]

private def fourScore (j : Nat) : Int := ([0,2,1,3] : List Int).getD j 0

theorem deletion_charge : ((List.range 4).all fun j => (List.range (j+1)).all fun k =>
    2*(fourScore (j-k)-fourScore j) ≤ (if j = 2 then 2 else -1)*(k : Int)) = true := by decide

-- Lexicographic rank of an unordered pair among six old (or six new) classes.
private def pairIndex (a b : Nat) := a*(13-a)/2 + (b-a)
private def arrow (a b : Nat) : Bool :=
  let d := (b/2 + 3 - a/2)%3
  (d == 1 && b%2 < 2-a%2) || (d == 2 && 2-a%2 ≤ b%2)

private def sortedEdge (a b c : Nat) : Bool :=
  if c < 6 then a/2 != c/2 &&
    !((arrow a b && arrow a c) || (arrow b a && arrow b c) || (arrow c a && arrow c b))
  else if b < 6 then (linkBits.getD (c-6) 0).testBit (pairIndex a b)
  else if a < 6 then (pairBits.getD (pairIndex (b-6) (c-6)) 0).testBit a
  else false

private def edge (a b c : Nat) : Nat :=
  let x := min a b
  let y := max a b
  if sortedEdge (min x c) (max x (min y c)) (max y c) then 1 else 0

private structure Row where
  colors : List Nat
  hist : List Nat

private def rows : List Row := [
  ⟨[0,0,0,0], [15,0,18,48,0]⟩,
  ⟨[0,0,0,1], [15,0,18,48,0]⟩,
  ⟨[0,0,0,2], [15,0,18,48,0]⟩,
  ⟨[0,0,0,3], [18,9,18,36,0]⟩,
  ⟨[0,0,1,1], [9,6,24,42,0]⟩,
  ⟨[0,0,1,2], [9,6,24,42,0]⟩,
  ⟨[0,0,1,3], [6,3,30,42,0]⟩,
  ⟨[0,0,2,2], [9,6,24,42,0]⟩,
  ⟨[0,0,2,3], [11,1,25,44,0]⟩,
  ⟨[0,0,3,3], [12,0,33,36,0]⟩,
  ⟨[0,1,1,1], [15,0,18,48,0]⟩,
  ⟨[0,1,1,2], [15,0,18,48,0]⟩,
  ⟨[0,1,1,3], [9,6,15,51,0]⟩,
  ⟨[0,1,2,2], [9,6,24,42,0]⟩,
  ⟨[0,1,2,3], [3,11,23,44,0]⟩,
  ⟨[0,1,3,3], [11,9,12,49,0]⟩,
  ⟨[0,2,2,2], [21,9,27,24,0]⟩,
  ⟨[0,2,2,3], [12,16,28,25,0]⟩,
  ⟨[0,2,3,3], [10,18,24,29,0]⟩,
  ⟨[0,3,3,3], [13,9,33,26,0]⟩,
  ⟨[1,1,1,1], [15,0,18,48,0]⟩,
  ⟨[1,1,1,2], [15,0,18,48,0]⟩,
  ⟨[1,1,1,3], [12,9,36,24,0]⟩,
  ⟨[1,1,2,2], [7,8,26,40,0]⟩,
  ⟨[1,1,2,3], [2,24,30,25,0]⟩,
  ⟨[1,1,3,3], [24,8,41,8,0]⟩,
  ⟨[1,2,2,2], [24,6,24,27,0]⟩,
  ⟨[1,2,2,3], [20,16,28,17,0]⟩,
  ⟨[1,2,3,3], [30,12,30,9,0]⟩,
  ⟨[1,3,3,3], [41,21,15,4,0]⟩,
  ⟨[2,2,2,2], [81,0,0,0,0]⟩,
  ⟨[2,2,2,3], [81,0,0,0,0]⟩,
  ⟨[2,2,3,3], [81,0,0,0,0]⟩,
  ⟨[2,3,3,3], [81,0,0,0,0]⟩,
  ⟨[3,3,3,3], [81,0,0,0,0]⟩]

private def assignments : List Nat → List (List Nat)
  | [] => [[]]
  | g :: gs => (groups.getD g []).flatMap fun x => (assignments gs).map (x :: ·)

private def faces : List Nat → Nat
  | [a,b,c,d] => edge a b c + edge a b d + edge a c d + edge b c d
  | _ => 5

private def groupLinkSum (root a b : Nat) : Nat :=
  ((groups.getD a []).flatMap fun x => (groups.getD b []).map (edge root x)).sum

theorem rooted_counts :
    ((List.range 6).all fun i => [2,3].all fun g =>
      groupLinkSum i 0 g + groupLinkSum i 1 g == 10) = true ∧
    ((List.range 6).map fun j =>
      [groupLinkSum (6+j) 0 0, groupLinkSum (6+j) 0 1, groupLinkSum (6+j) 1 1]) =
        [[5,5,5],[4,6,4],[5,5,5],[4,6,4],[4,6,4],[5,5,5]] := by decide

private def checkRow (r : Row) : Bool :=
  let values := (assignments r.colors).map faces
  (List.range 5).map (fun j => values.count j) == r.hist && r.hist.getD 4 1 == 0

private def orderedGroups : List (List Nat) :=
  (List.range 4).flatMap fun a => (List.range 4).flatMap fun b =>
  (List.range 4).flatMap fun c => (List.range 4).flatMap fun d =>
    if a ≤ b ∧ b ≤ c ∧ c ≤ d then [[a,b,c,d]] else []

theorem groups_complete : rows.map Row.colors = orderedGroups := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem four_point_counts : rows.all checkRow = true := by decide

private def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)

private def signed (n : Nat) : Int := if n%2 == 0 then 1 else -1

-- Sixteen times the coefficient of s^i h^j z^k in the unordered group's probability.
private def massCoeff (r : Row) (i j k : Nat) : Int := Id.run do
  let a := r.colors.count 0
  let b := r.colors.count 1
  let c := r.colors.count 2
  let d := r.colors.count 3
  if i < c+d || k < d then return 0
  let hCoeff : Int := ((List.range (j+1)).map fun t =>
    (choose a t : Int) * choose b (j-t) * signed (j-t)).sum
  let ways := choose 4 a * choose (4-a) b * choose (4-a-b) c
  return (ways * 2^(4-a-b) * 2^j : Nat) * hCoeff *
    choose (a+b) (i-c-d) * signed (i-c-d) * choose c (k-d) * signed (k-d)

private inductive Stat | density | fourQ | square

private def statWeight (v : Stat) (r : Row) : Nat :=
  let t := r.hist.getD 1 0
  let u := r.hist.getD 2 0
  let w := r.hist.getD 3 0
  match v with
  | .density => t+2*u+3*w
  | .fourQ => 2*t+u+3*w
  | .square => u+3*w

-- Right-hand coefficients scaled by 108.
private def expected : Stat → Nat → Nat → Nat → Int
  | .density,0,0,0 => 60
  | .density,1,2,1 => -144
  | .density,2,0,2 => -36
  | .fourQ,0,0,0 => 36
  | .fourQ,1,2,1 => -96
  | .fourQ,2,0,1 => 12
  | .fourQ,2,0,2 => -36
  | .square,0,0,0 => 35
  | .square,0,2,0 => 8
  | .square,1,0,1 => -6
  | _,_,_,_ => 0

private def expansion (v : Stat) : Bool :=
  let (order, den) : Nat × Nat := match v with
    | .density => (4,4) | .fourQ => (4,6) | .square => (2,6)
  (List.range 3).all fun i => (List.range (order+1)).all fun j =>
    2*i+j > order || (List.range 5).all fun k =>
      let num := (rows.map fun r => massCoeff r i j k * statWeight v r).sum
      108 * num == expected v i j k * (16*81*den : Nat)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem leading_coefficients :
    expansion .density = true ∧ expansion .fourQ = true ∧ expansion .square = true := by decide

end TetrahedronFourPointPerturbation

