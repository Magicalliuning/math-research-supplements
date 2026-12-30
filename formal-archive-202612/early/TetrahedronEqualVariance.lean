import Std.Tactic

/-!
# 同为密度 5/9、共度方差 5/324 的两个极限超图

本文件给出九类例子，并说明为何前一文件的双计数也适用于更宽的结构条件。

## 九类参照

每个大部设三层。同一部内的相对质量从低到高为 t、1-2t、t。每个大部占全体质量的
1/3。相邻两部的定向按层号之和小于 3 判定正向。跨部且没有出度二顶点的三元组取为边。
两部间的出邻集嵌套，故按 2+2 分布的四点不能组成四面体；其余分布由同部缺边或
五条有向边排除。各类型的出邻质量都为 1/3。随机三点同部的概率为 1/9，
非同部三点中出现出度二顶点的概率为 3(1/3)²，其中该顶点唯一。因此边密度恒为 5/9。

归一化共度 D 按独立抽取两个顶点计算。每个共度对层质量是线性的，因此方差对 t 连续。
在 t=1/5，方差为 842/50625，大于 5/324。在 t=1/4，方差为 77/5184，小于 5/324。
由介值定理存在 t∈(1/5,1/4) 使方差精确等于 5/324。可以用越来越大的有限吹胀图
逼近这些质量。下方核验二阶矩的整数分子和九个不同的出邻集合。

## 六类指定边一定有正比例缺失

固定上述 t。每个原类型 x 的质量至少为 1/15。出邻集合 O_x 的质量均为 1/3；
九个集合两两不同，故对任意不同的类型 x、y，O_x 与 O_y 的交集质量至多为 1/3-1/15。

现在任意把顶点质量分成六个等大的新类，按照两层参照指定边。允许任意拆分九个原类型。
对每个原类型选与其交集质量最大的新类，该交集至少 1/90。鸽巢原理给出两个不同的
原类型 x、y 选了同一个新类 i。设 U 为 i 在六类参照中所指向的两个新类的并集，
质量 1/3。于是 μ(U∖O_x)+μ(U∖O_y)≥1/15。

若前两点同时在 i 的原类型 x 中，第三点在 U∖O_x，该指定边就会缺失。
对 y 的同类事件与之不交。随机三点中前两点同新类、第三点在其出邻集的概率是
6·(1/6)²·(1/3)=1/18；故指定边缺失比例至少为
18·(1/90)²·(1/15)=1/6750。该下界对所有六等分都成立，且此例的边密度仍恰为 5/9。

## 对固定六层参照的单侧稳定性

在两层参照（总共六个细类）中记 B 为损失的 2+1 型旧边，J 为损失的三个大部
各一点的旧边，A 为新增的非同部边。新增的同部边分成 I₀ 和 I₁，前者三点全在
一个细类，后者在一部的两个细类中按 2+1 分布。固定一个细类 i，记 j 为同大部
的另一个细类。i 和 j 各指向两个细类，其中恰有一个共同出邻类。

三点都在 i 的一条内部边有 2m 个见证，破坏见证的旧边全是指定边，每条至多
计入 m-2 次，故 2I₀≤M。对于多数点在 i、少数点在 j 的每条内部边，
分别从 i 的独有出邻类和共同出邻类取见证，各有 m 个。每个见证要么损失含同细类
一对的指定边，要么损失含 i、j 混合对的旧边。将指定边损失按独有或共同目标分为
Mₚ、M𝚌，混合对旧边的损失同样分为 Bₚ、B𝚌。独有目标处的一条混合对损失只能服务
于一个固定的多数类，至多计入 m-1 次；共同目标处则至多计入 2m-2 次。
指定边损失固定了多数类的一对，至多计入 m 次。因此
I₁≤Bₚ+Mₚ 且 I₁≤2B𝚌+M𝚌，其中 B=Bₚ+B𝚌+M、M=Mₚ+M𝚌。
合并得 I₀+I₁≤2B/3+M/2。

令 η=max(0,e(T)-e(H))。利用 B+J≤I₀+I₁+A+η 并消去 B、J，
得到 |E(H)△E(T)|≤6A+3M+5η。前一文件给出 A≤G+√(2G(L-1)M)。
所以当 m→∞、M=o(n³) 且 e(H)≥e(T)-o(n³) 时，整个 H 与 T
的边集只差 o(n³) 条。这比单纯的密度上界多给出了对所有三元组的控制。

## 更广的充分条件

可用任意平衡、出度正则的完全三部定向代替标准层号阈值，只须每个细类上的方向一致，
且任意两个大部间的出邻集合嵌套。细类等大，各大部有 L 个顶点，各顶点有 L 个出邻点。
对同部三点按其在后继部的出邻集大小排序。在前驱部它们的出邻集反向嵌套：
总出度相等，且同样两两可比。若在后继部等大则两侧出邻集都相同。
两个方向的共同中位点给出恰好 L 个外部见证。非同部缺边的出度二中心仍唯一；
每个组由一个细类和其出邻点中的一个无序对确定。故前一文件的碰撞计数及
p*≤5/9+1/(3m)+√(2ρ)/3 原样成立，其中 m 是细类大小。

这包括上述九类构造的有限近似：在三个大部取相同的有理层质量，用复制细类的方式
实现该质量；源自同一层的多个细类可以有完全相同的出邻集。由此可以保留指定边，
同时使每个细类的顶点数趋于无穷。由一般无四面体条件推出这样的定向参照，
或处理对所有参照都有明显缺失的超图，仍是开放步骤。
-/

namespace TetrahedronEqualVariance

abbrev Label := Fin 9
private def labels : List Label := [0,1,2,3,4,5,6,7,8]

private def arrow (i j : Label) : Bool :=
  i.val/3 != j.val/3 &&
    (if (i.val/3 + 1) % 3 == j.val/3
     then decide (i.val%3 + j.val%3 < 3) else decide (3 ≤ i.val%3 + j.val%3))

private def edge (i j k : Label) : Bool :=
  !(i.val/3 == j.val/3 && i.val/3 == k.val/3) &&
    !((arrow i j && arrow i k) || (arrow j i && arrow j k) || (arrow k i && arrow k j))

/-- For relative masses (1/c,(c-2)/c,1/c), the sum of all weights is 3c. -/
private def weight (c : Nat) (i : Label) : Nat :=
  if i.val%3 == 1 then c-2 else 1

private def codegree (c : Nat) (i j : Label) : Nat :=
  (labels.map fun k => if edge i j k then weight c k else 0).sum

private def moment (c exponent : Nat) : Nat :=
  (labels.flatMap fun i => labels.map fun j =>
    weight c i * weight c j * (codegree c i j)^exponent).sum

theorem distinct_outgoing_sets : ∀ i j : Label, i ≠ j →
    ∃ k : Label, arrow i k = true ∧ arrow j k = false := by decide

set_option maxRecDepth 10000 in
/-- Divisors for the first and second moment are (3c)^3 and (3c)^4. -/
theorem endpoint_moments :
    moment 5 1 = 1875 ∧ moment 5 2 = 16467 ∧
    moment 4 1 = 960 ∧ moment 4 2 = 6708 := by decide

theorem variance_straddles :
    5 * 50625 < 842 * 324 ∧ 77 * 324 < 5 * 5184 := by decide

theorem six_class_average :
    18 * 6750 = 90^2 * 15 := by decide

/-- Loss accounting for both kinds of internal edge. Counts are not densities. -/
theorem six_class_stability_budget
    (same mixed added lostAcross missingPrivate missingCommon lostPrivate lostCommon slack : Nat)
    (hs : 2*same ≤ missingPrivate + missingCommon)
    (hp : mixed ≤ lostPrivate + missingPrivate)
    (hc : mixed ≤ 2*lostCommon + missingCommon)
    (near : missingPrivate + missingCommon + lostPrivate + lostCommon + lostAcross ≤
      same + mixed + added + slack) :
    missingPrivate + missingCommon + lostPrivate + lostCommon + lostAcross +
      same + mixed + added ≤ 6*added + 3*(missingPrivate+missingCommon) + 5*slack := by
  omega

end TetrahedronEqualVariance
