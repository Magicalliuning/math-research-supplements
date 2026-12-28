import Std.Tactic

/-!
# 两个链接图的公共独立集与四面体密度

## 不需要限制层数的局部不等式

参照的三个大部等大，各有 L 个等质量位置。位置容许吹胀。
跨部完全定向，每个位置有 L 个出邻点，同一侧在另一部的出邻集按包含关系排列。
记 T(x,u,v) 为参照边：三点跨部，且无点同时指向其余二点。重复类型仍按此判定。
令 μ 是参照的均匀概率测度，D(x,y)=μ{w:T(x,y,w)}。
对任意两个根 x,y 及任意子集 S，记

    B = Pr[u,v∈S，且 T(x,u,v)、T(y,u,v) 均成立]。

u,v 独立抽样，有放回。则 (μ(S)-D(x,y))₊² ≤ (5/2)B。特别地，原共邻集
N={w:T(x,y,w)} 达到公共链接图的最大独立集质量。允许每个位置只取一部分：
先将各位置等分复制，适用整数证明，再用有理逼近。复制不改变参照规则。

证明。各部按其在后继部的出度递减排序。前驱部的出度递增，因为总出度为 L。
嵌套性保证出邻集在后继部是初段，在前驱部是终段。若某部的初段长度函数为 f，
下一部相应函数为其 Ferrers 图的转置（方向互补）。转置两次复原，三个大部首尾相接，
故三函数相同且 i<f(j) ⇔ j<f(i)。沿相反循环重新排序也有同一结论，函数可以改变。
以下先用位置数，不除以 3L。共同入邻点在每个所属大部内形成公共链接的团，含自环。

若 x,y 同部 A，则 A 外的非共同入邻点恰为 N。记 d=|N∖S|、a=|S∩A|。
对任一 z∈A，x,y,z 的中位层有 L 个出邻点 w。每个这种 w 都使三对同部点
分别与 w 成边，故在 N 中且是 z 的冲突邻点。贡献的无序跨部冲突至少为
a·max(0,L-d) ≥ max(0,a-d)²。共同入邻点至多分布于两个团。若其中各有 c₁,c₂
个选中位置，系数 5/2 来自 (c₁+c₂+u)² ≤ (5/2)(c₁²+c₂²+2u²)。

若根跨部，重排循环使 x=A_a → y=B_b。写 h=f(a), k=f(b), r=min(h,k)。
不在 N 的位置分为 O_x 和共同入邻点，后者在 C 部形成一个团。
O_x 由 B_[0,h) 和 C_[h,L) 组成。将它分组，同时给每组同样数目的位置编号 j。
每个 j 指定一或两个互异备选位置，全部位于 N；不同 j（包括不同组）的备选集合不交。
该组每个 z 与每个编号 j 至少有一个备选位置 w 满足 T(x,z,w) 且 T(y,z,w)。
具体如下，区间左闭右开。

* 第一组任选 B_[0,h) 中 r 个。编号 j∈[0,r)，备选 C_j、A_j。
  对 z=B_t，若 j<f(t) 取 C_j，否则取 A_j。
* 第二组为余下的 B 点及 C_[max(h,k),L)。编号 j∈[k,L)，只用 A_j。
  组大小为 h-r+L-max(h,k)=L-k。在后一个 C 区间中 t≥h>b，故 f(t)≤k。
* 第三组为 C_[h,k)，若 h≥k 则为空。编号 j∈[h,k)，备选 A_j、B_j。
  对 z=C_t，若 j<f(t) 取 A_j，否则取 B_j。

一些方向可直接从区间读出。每一格的三个旧面在下方 Lean 的 witness 引理中核验。
对大小 n_i 的组，令 g_i 为其中选中的点数，d_i 是它的备选位置中未选中的总数。
至少 max(0,n_i-d_i) 个编号的所有备选位置都被选中。因此该组贡献至少
g_i·max(0,n_i-d_i) ≥ max(0,g_i-d_i)² 个无序冲突，各组无重复。
Σd_i≤|N∖S|。若团内选中 c 个，u_i=max(0,g_i-d_i)，超出 |N| 的部分
至多 c+Σu_i，有序冲突至少 c²+2Σu_i²。加权 Cauchy 给出相同的系数 5/2。
上述论证也给出自环独立集的上界；N 本身独立由 T 无四面体给出
（同部三点、2+1+1 型的五条弧、2+2 型嵌套排除有向四环）。

## 对任意无四面体超图的应用

在任意有限无四面体超图 H 中独立均匀抽取外部测试顶点 u,v；这里“外部”只是
抽样角色，允许与参照样本重合。用一个概率耦合选择 H 的测试点 w 和参照位置 z，
要求 z 均匀。每个 u 可选择参照根 x(u)。设 ε 为对独立的两个耦合样本
(w,z),(w',z')，T(x(u),z,z') 为真而 H(u,w,w') 为假的概率（也平均 u）。
令 δ_w=Pr[H(u,v,w)] 为 w 的归一化顶点度，ν 为 x(u) 的分布，并写
Γ=E_t(ν(O_t)-1/3)²，其中 t 按参照均匀抽取。则

    E_w δ_w ≤ 5/9 - Γ + √(5ε).

证明。固定 u,v，在耦合空间取 S={ (w,z): H(u,v,w) }。公共链接冲突意味着
H(u,w,w') 或 H(v,w,w') 缺失，而两条相应参照边均为真，否则四点组成四面体。
重复顶点不会构成四个真面。由并集界和上式，平均冲突概率至多 2ε，
再用 Cauchy 得 E μ(S) ≤ E D(x(u),x(v)) + √(5ε)。
对同部根，N 的补集是该部与共同入邻集；对跨部根，补集是出弧起点的所有出邻点
与共同入邻集。两种情况下 D(x,y)=2/3-μ{t:t→x 且 t→y}。
所有根的入度为 L，故 E_t ν(O_t)=1/3。展开平方给出 E D=5/9-Γ。
任意耦合可视作分裂各参照位置，并在各位置内按条件概率选择 S，因此第一节适用。

若 H 的每个顶点度至少为 5/9+η，则对每个耦合、每个根指派都有
ε≥(η+Γ)²/5。对普通边数极值序列可用标准删点获得最小归一化顶点度趋于
Turán 密度的序列；有限图上也可直接用使三次边密度最大的顶点权重，其正权位置
的归一化顶点度相等。这允许在任何正质量的顶点子集上选择 w，无须限制子集内部
或其补集内部的边。等号参照自身用同一位置耦合，ε=Γ=0。本判据仍需从一般图中
找出误差足够小的耦合，或另行处理对每种耦合均有正误差的分支。

## 六点整数证书在一般图上的方差界

同目录的 TetrahedronCodegrees.ts 与 TetrahedronCodegrees.json 核验以下界。
写 p=5/9+δ，D 是归一化共度。一般无四面体图满足

    Var(D) ≥ 27/8000 + (2647680713/10¹⁰)δ - δ²。

权系数来自证书的 density 乘子。若 δ>0，由四点至多三面的平均计数有
p≤3/4，故此下界严格大于 27/8000。对在全部正权点上顶点度相等且
5/9≤p≤279/500 的图，另一证书给出 Var(D)≥171/50000+δ/10-δ²。
固定一个边密度超过 5/9 的有限反例见证，在其权重单纯形最大化边密度，
所得正权支撑上顶点度相等，且 p 至多为普通 Turán 密度；Jeong 等的
七点上界小于 279/500（https://arxiv.org/abs/2609.27495v2）。
因此选择这种驻定见证时，方差必须严格大于 171/50000。
一般上侧界 Var(D)≤1/3-p² 来自已知的共度平方和定理。

## 参照方差的精确范围以及同方差的连续例子

把每部质量归一为 1，令 U 是随机位置在后继部的出邻质量，V 是其独立副本，
W=|U-V|。由三个自转置的 Ferrers 图相同，给定第一根，第二根在三个大部的贡献
可用同一个独立层号配对。在同部时两个根的共同入邻质量为 (1-W)/3，
在另两部时对应 (U-V)₊/3、(V-U)₊/3。因此 3D 的分布是 1+W、2-W、2
的等权混合。该叙述对固定第一根也成立，此时 U 固定。特别地，D 至少有 1/3 的
质量落在 2/3，去掉该固定质量后关于 1/2 对称。令 F 为 U 的累积分布函数，有

    Var(D) = 2/81 - (2/27)E[W(1-W)]
           = 1/81 + (4/27) Var_{t∼Unif[0,1]}(F(t)-t).

第二式用 E|U-V|=2∫F(1-F)、E|U-V|²=2Var(U)、EU=1-∫F、
EU²=1-2∫tF 展开即可，允许原子。因此所有此类参照的方差在 [1/81,2/81]。
在闭包中整个区间都能取到。具体取每部均匀实数层号 x，向后继部的 y 发弧
当且仅当 x+y<2-s，0≤s≤1。出邻总质量恒为 1/3；嵌套排除四面体。
U=min(1,2-s-x)，有 1-s 的质量在 1，其余为 [1-s,1] 上密度 1 的连续部分。
按两次取样落在连续部分的次数积分，得 E[W(1-W)]=s²-4s³/3+s⁴/2。
该多项式导数为 2s(1-s)²，在 (0,1) 为正。s=1/2 时小于 1/8，
s=2/3 时大于 1/8，故唯一一个中间参数给出 Var(D)=5/324，且 p=5/9。

此连续例子与任何 k 类模型的三元组分歧概率至少 s³/(54k)>1/(432k)。
模型允许任意拆分、任意权重和任意三类标签规则。对固定第一点及其近似标签，
模型的共度至多有 k 个值。当第二点在同部，两点均落在长 s 的连续段时，
真实共度为 (1+|x-y|)/3。到 k 个候选值的距离在长 l 区间的积分至少
l²/(4k)（按最近点切段，每段积分至少该段长度平方的四分之一）。
按 y<x 与 y>x 分段，积分变量变化的因子 3 和同部概率 1/3 抵消；
再积分第一点得 ∫₀ˢ(t²+(s-t)²)/(36k)dt=s³/(54k)。
条件期望三角不等式把共度差下界传给三元组分歧。有限吹胀可逼近该连续构造。

## 方差靠近两端时的定量结构（限于上述参照族）

在每部的单位区间用递减分位函数 f 表示后继部的出邻质量。
令 v=Var(D)，k=(27/4)(v-1/81)。写 A(t)=F(t)-t，平均为 m，方差为 k。
若 m≥0，在 [1-m,1] 上用 A(t)≤1-t，得 k≥m³/3；若 m≤0，则在 [0,-m]
上用 A(t)≥-t 得同样的绝对值界。故 ∫|F(t)-t|≤√k+(3k)^(1/3)。
按分位数耦合，此积分等于 ∫|f(x)-(1-x)|dx（两边都是两条分布曲线间的面积）。
把参照与连续阈值 x+y<1 的例子按共同层号耦合，跨部方向的分歧概率为后一个
积分的 2/3 倍，三次并集界给出三元组分歧至多 2[√k+(3k)^(1/3)]。
特别是 v=1/81 在此族闭包中确定了连续阈值参照。

另一端令 e=27(2/81-v)。写 T 的部间方向矩阵为 W(x,y)=1_{y<f(x)}，
它对称，任意两行嵌套。独立抽两行两列，矩形四角恰有奇数个 1 的概率为 e：
给定两行，它们恰在长 d=|f(x)-f(x')| 的列区间上不同，奇数事件概率为 2d(1-d)。
由平均法可固定一行一列，使以它们为锚点的奇数矩形概率至多 e。因此 W 与
a(x) XOR b(y) 的分歧至多 e（用锚行锚列和交点重构每一格）。
令 a,b 的取一概率为 α,β。异或矩阵在随机二行二列构成棋盘格的概率是
4α(1-α)β(1-β)。嵌套矩阵从不出现棋盘格，四次并集界给出
α(1-α)β(1-β)≤e。故 a,b 中至少一个距常函数的分歧至多 2√e。
于是 W 距某个单变量函数 h 的分歧至多 ξ=e+2√e。由 W 对称，
Pr[h(x)≠h(y)]≤2ξ，所以 h 到最近常函数的分歧至多 2ξ。
由此 W 到一个常方向的分歧至多 3ξ，整个超图到经典循环构造的三元组分歧
至多 6(e+2√e)。特别是 v=2/81 在此族中确定了经典构造，允许循环方向反转。
这两条稳定性界均未对一般无四面体图作分类。

## 两个不同根型的线性误差界，允许任意有限层数 L

沿用开头的设定，以 f(a) 为层 a 的后继出邻位置数。若 x,y 跨部，或同部且
f(x 的层)≠f(y 的层)，则对任意部分取格的集合 S 都有

    μ(S) ≤ D(x,y)+(3L/2)B。

证明分两步。先看公共链接交图，其自环位置就是共同入邻位置，分属至多两个团。
最大独立集的大小 α=3L D 已在开头证明。现证明每个自环位置都通过一条跨位置
的边邻接每个最大独立集 M 中至少一个位置。

对于同部但不同型的根，仍写 N 为原共邻集，记 d=|N∖M|，a=|M∩A|，
其中 A 是根所在的部。独立集不含自环，故 |M|=|N| 蕴含 a=d。
若 a>0，开头的中位数计数表明 d≥L，于是 a=d=L，M 含整个 A。
每个 w∈N 都从至少一个根 u 收到弧。点对 (u,w) 在公共链接中有边：
就根 u 本身而言，T(u,u,w) 成立；就另一根而言，面就是原边 xyw。
故 M 不含任何 w∈N，只能等于 A。但 |N|=L+|f(x 的层)-f(y 的层)|>L，矛盾。
所以 M=N。若 z 有自环，z 在 A 外且向两根发弧，其所在部的每一点均与 z
在公共链接相连。N 在 A 外的每一部至少有 |f(x 的层)-f(y 的层)| 个位置。

对于跨部根，重排循环使 x=A_a→y=B_b，写 h=f(a)、k=f(b)。若有自环则它在
C 中，写作 z=C_t，必有 k≤t<h。令 s=f(t)，由自转置性、b<h 得 a<s≤b<h 且 a<k。
每个 C 点、每个 i≥max(s,k) 的 A_i 和每个 i<s 的 B_i 都与 z 冲突，
三条判断在下方 dominance 引理中核验。z 的非邻点总数至多
max(s,k)+L-s=L+(k-s)₊，严格小于 α=2L-h+k，两者至少相差
L-h+min(s,k)≥1。因而每个最大独立集都与 z 有边。

最后令 x_i=3L μ(S∩位置 i)，取值于 [0,1]，b=(3L)²B。需证 Σx_i-b/2≤α。
固定有自环的坐标，左边对每个其余坐标都是仿射函数，故可逐个改取 0 或 1
而不降低其值。若有相邻的两个 1，去掉一个，损失的 1 由交叉项的减少补足。
所得无自环的选中位置是独立集 M。与 M 相邻的自环位置去掉也无损，
因为它与至少一个 1 有跨边。剩余自环位置分属至多两个团；每个团若所选
质量合计 t，净贡献至多 t-t²/2≤1/2。若 |M|<α，两个团的总贡献至多 1；
若 |M|=α，上一步表明无剩余自环位置。除以 3L 即得线性界。
其常数随 L 增长；开头的平方根界对任意根及任意 L 一致。

### 对权重局部最优候选图的推论

令 μ 是使实际无四面体图 H 的加权边密度局部最大的权重，限制在正权支撑上。
检测旧点的实际边缘分布也取 μ，耦合到均匀参照。将根分为两个正质量组 P,N，
分布记作 ν,η，μ=aν+(1-a)η。要求跨组预测根总满足上述不同根型条件。
记 K(u,v)=E_{w~μ}H(u,v,w)，对分布双线性延伸。沿 ν-η 的一阶、二阶最优性
给 K(μ,ν-η)=0 和 K(ν-η,ν-η)≤0，因此
K(ν,η)=p-a(1-a)K(ν-η,ν-η)≥p。若两组单根的条件漏边概率为 ε_P、ε_N，
预测两根在测试点上的共同冲突期望至多 ε_P+ε_N。记 l_P(t)、l_N(t) 为位置 t
向相应组随机预测根发弧的概率。将线性界只用在跨组根对，得到

    p ≤ 2/3 - E_t[l_P(t)l_N(t)] + (3L/2)(ε_P+ε_N)。

若 P 中条件于层号后三部等概率，则对任意 t，l_P(t)=1/3，因为 t 在每个
层号的三个位置中恰指向一个。恒有 E l_N=1/3。于是右边首两项合为 5/9。
例如两组使用互不相交的 f 值，满足跨组不同型。对两组都取正质量且层内
分部均匀的参照，取分组为 f 值的两组即能等号达到；单一 f 值的退化情形除外。
对任意权重最优的一般候选，仍须找出足够准确的测试或排除其不存在的情形。

特别地，当实际根也使用同一个均匀耦合来预测它在参照中的位置时，可直接按 f 值切分。
对方差恰为 5/324 的任意上述参照，E[W(1-W)]=1/8；由 W(1-W)≤1_{U≠V}/4，
各 f 值质量的平方和≤1/2，故最大原子的质量≤1/√2。一定能选一组 f 值使两侧
质量均不小于 1-1/√2：有质量≥1/3 的原子就单独取它，否则依次取到至少 1/3，
总量小于 2/3。两侧在各自的每一层均三部等权，故在同一耦合下若总漏边率为 ε，
则 p-5/9≤3L ε/[2(1-1/√2)]。在原始六格参照上两侧正好各半，得到 p-5/9≤6ε。
随机耦合也可用，只需把根的随机标签加入取样空间；权重变分使用 P,N 在实际点上
的条件边缘分布。上述方差条件是对所比较的参照给定，并未假设实际图的方差也相同。

也可以在完全不要求权重最优的情形逐块使用此式的跨组估计。记 p_P、p_N 为
两个条件分布各自的三点密度，b=1-a。按三次取样的组标签展开总有
p=a³p_P+b³p_N+3ab K(ν,η)。因此若两组各自密度≤5/9 且 l_P 恒为 1/3，则

    p-5/9 ≤ (9L/2)ab(ε_P+ε_N)。

任一有限加权反例都能缩小到每个非空真子集在继承并归一化的权重下密度≤5/9
的反例。在这个最小支撑上可对任意实际顶点的非平凡划分使用上式，只要满足
相应预测条件。对一般图也可反复划分，每一块使用自己的均匀参照及层数。
若一块在整图中质量 w，该块误差对根节点超额的贡献至多
(9/2)w³ L ab(ε_P+ε_N)，叶块的剩余贡献为 Σw³(p_叶-5/9)。
例如各层最大块质量趋于零时此剩余项必趋于零。跨组估计均用该块的
实际条件分布作测试点的边缘分布。这个递推未假设不同块的参照能拼成一个全局划分。
-/

namespace TetrahedronCommonLinks

inductive Vertex where
  | A (i : Nat) | B (i : Nat) | C (i : Nat)

open Vertex

def part : Vertex → Nat
  | A _ => 0 | B _ => 1 | C _ => 2

def arrow (f : Nat → Nat) : Vertex → Vertex → Prop
  | A i, B j | B i, C j | C i, A j => j < f i
  | B i, A j | C i, B j | A i, C j => f i ≤ j
  | _, _ => False

def edge (f : Nat → Nat) (x y z : Vertex) : Prop :=
  ¬ (part x = part y ∧ part y = part z) ∧
  ¬ (arrow f x y ∧ arrow f x z) ∧ ¬ (arrow f y x ∧ arrow f y z) ∧
  ¬ (arrow f z x ∧ arrow f z y)

def witness (f : Nat → Nat) (x y z w : Vertex) : Prop :=
  edge f x y w ∧ edge f x z w ∧ edge f y z w

section
variable {L : Nat} {f : Nat → Nat} {a b t j : Nat}
variable (symm : ∀ i < L, ∀ k < L, i < f k ↔ k < f i)
variable (ha : a < L) (hb : b < L) (ht : t < L) (hj : j < L)
variable (hab : b < f a)
include symm ha hb ht hj hab

private theorem lowBC (htb : t < f a) (ja : j < f a) (jb : j < f b) (jt : j < f t) :
    witness f (A a) (B b) (B t) (C j) := by
  have := symm a ha b hb
  have := symm a ha t ht
  have := symm a ha j hj
  have := symm b hb j hj
  have := symm t ht j hj
  simp [witness, edge, part, arrow] <;> omega

private theorem lowBA (htb : t < f a) (jt : f t ≤ j) :
    witness f (A a) (B b) (B t) (A j) := by
  have := symm a ha b hb
  have := symm a ha t ht
  have := symm t ht j hj
  simp [witness, edge, part, arrow] <;> omega

private theorem highBA (htb : t < f a) (jb : f b ≤ j) :
    witness f (A a) (B b) (B t) (A j) := by
  have := symm a ha b hb
  have := symm a ha t ht
  have := symm b hb j hj
  simp [witness, edge, part, arrow] <;> omega

private theorem highCA (ta : f a ≤ t) (tb : f b ≤ t) (jb : f b ≤ j) (jt : f t ≤ j) :
    witness f (A a) (B b) (C t) (A j) := by
  have := symm a ha b hb
  have := symm a ha t ht
  have := symm b hb t ht
  have := symm b hb j hj
  have := symm t ht j hj
  simp [witness, edge, part, arrow] <;> omega

-- This extra option allows all high C sources to share the large pool with B sources.
private theorem highCC (ta : f a ≤ t) (tb : f b ≤ t) (ja : j < f a) (jb : j < f b) :
    witness f (A a) (B b) (C t) (C j) := by
  have := symm a ha b hb
  have := symm a ha j hj
  have := symm a ha t ht
  have := symm b hb j hj
  have := symm b hb t ht
  simp [witness, edge, part, arrow] <;> omega

omit hab in
private theorem middleCA (ta : f a ≤ t) (tb : t < f b) (jb : j < f b) (jt : j < f t) :
    witness f (A a) (B b) (C t) (A j) := by
  have := symm a ha b hb
  have := symm a ha t ht
  have := symm b hb t ht
  have := symm b hb j hj
  have := symm t ht j hj
  simp [witness, edge, part, arrow] <;> omega

omit hab in
private theorem middleCB (ta : f a ≤ t) (tb : t < f b) (ja : f a ≤ j) (jt : f t ≤ j) :
    witness f (A a) (B b) (C t) (B j) := by
  have := symm a ha b hb
  have := symm a ha t ht
  have := symm b hb t ht
  have := symm a ha j hj
  have := symm t ht j hj
  simp [witness, edge, part, arrow] <;> omega
end

theorem pool_sizes (L h k : Nat) (hh : h ≤ L) (hk : k ≤ L) :
    h - min h k + (L-max h k) = L-k := by omega

theorem conflict_count (g n d : Nat) (hg : g ≤ n) :
    (g-d)*(g-d) ≤ g*(n-d) :=
  Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le_sub_right hg d)

theorem different_parts_cauchy (c u v w : Int) :
    2*(c+u+v+w)^2 ≤ 5*(c^2+2*(u^2+v^2+w^2)) := by
  have := Int.sq_nonneg (c-2*u)
  have := Int.sq_nonneg (c-2*v)
  have := Int.sq_nonneg (c-2*w)
  have := Int.sq_nonneg (u-v)
  have := Int.sq_nonneg (v-w)
  have := Int.sq_nonneg (w-u)
  grind

theorem same_part_cauchy (c d u : Int) :
    2*(c+d+u)^2 ≤ 5*(c^2+d^2+2*u^2) := by
  have := Int.sq_nonneg (c-d)
  have := Int.sq_nonneg (c-2*u)
  have := Int.sq_nonneg (d-2*u)
  grind

/-- For s=n/d the numerator is 6 d^4 times E[W(1-W)]. -/
private def num (n d : Int) := 6*n^2*d^2-8*n^3*d+3*n^4

theorem variance_target_bracket :
    8*num 1 2 < 6*2^4 ∧ 6*3^4 < 8*num 2 3 := by decide

theorem scaled_derivative (n d : Int) :
    12*n*d^2-24*n^2*d+12*n^3 = 12*n*(d-n)^2 := by grind

section dominance
variable {L : Nat} {f : Nat → Nat} {a b t i : Nat}
variable (symm : ∀ u < L, ∀ v < L, u < f v ↔ v < f u)
variable (ha : a < L) (hb : b < L) (ht : t < L) (hi : i < L)
variable (hab : b < f a) (htx : t < f a) (hyt : f b ≤ t)

include symm hi ht hb hyt in
private theorem dominanceA (hi₁ : f t ≤ i) (hi₂ : f b ≤ i) :
    edge f (A a) (C t) (A i) ∧ edge f (B b) (C t) (A i) := by
  have := symm i hi t ht
  have := symm i hi b hb
  simp [edge, part, arrow] <;> omega

include symm hi ha htx in
private theorem dominanceB (hi₁ : i < f t) (hi₂ : i < f a) :
    edge f (A a) (C t) (B i) ∧ edge f (B b) (C t) (B i) := by
  have := symm a ha i hi
  simp [edge, part, arrow] <;> omega

include htx hyt in
private theorem dominanceC :
    edge f (A a) (C t) (C i) ∧ edge f (B b) (C t) (C i) := by
  simp [edge, part, arrow] <;> omega

include symm ha ht in
private theorem interior_rectangle (htx' : t < f a) (hit : f i ≤ t) :
    edge f (A a) (A i) (B t) ∧ edge f (B b) (A i) (B t) := by
  have := symm a ha t ht
  simp [edge, part, arrow] <;> omega

theorem dominance_count (L h k s : Nat) (hh : h ≤ L) (hs : 0 < s) (hk : 0 < k)
    (hsl : s ≤ L) : max s k + (L-s) < 2*L-h+k := by omega

theorem clique_cost (n d : Int) : 2*n*d - n^2 ≤ d^2 := by
  have := Int.sq_nonneg (d-n)
  grind
end dominance

end TetrahedronCommonLinks
