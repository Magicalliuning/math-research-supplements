# 方形 Delacorte 棋盘上同时保分的标签置换与格点置换

题号 `DELACORTE-ALL-ORDERS-PAIRED-SYMMETRY`　版本 `R1-DELACORTE-PAIRED-v1`

**定理（`Delacorte.paired_symmetry`）**　对每个整数 $n\ge 3$ 和每对预先固定的标签置换 $g$、格点置换 $h$，所有布局 $p$ 都满足 $S(h\circ p\circ g^{-1})=S(p)$，当且仅当 $g$ 保持非对角的每项最大公约数，且 $h$ 保持所有格点对的平方欧氏距离。

两个置换之间不存在使每张棋盘都保分的非平凡补偿。证明先从两次不交交换读出格点差向量之间的内积关系。关键在于，删去至多四个格点后，余下格点的两点差仍张成整个平面。这使我们可以把无公共端点时的内积关系延伸到同一条线段的平方长度。恢复距离后，再用一次交换和原分数消去标签表中的加性误差。

## 1. 问题与计分

> 判定以下全称等价式。对每个整数 n≥3，令 L={1,…,n²}，C={0,…,n−1}²，D((x,y),(u,v))=(x−u)²+(y−v)²。对双射 p:L→C 定义 S(p)=∑_{i,j∈L, i<j} gcd(i,j)·D(p(i),p(j))。对每个固定的置换对 g:L→L、h:C→C，是否均有 (∀双射 p:L→C，S(h∘p∘g⁻¹)=S(p)) ↔ ((∀i,j∈L，i≠j → gcd(g(i),g(j))=gcd(i,j)) ∧ (∀a,b∈C，D(h(a),h(b))=D(a,b)))？

以下把格点视为整数向量。写 $W(i,j)=\gcd(i,j)$、$D(x,y)=\lVert x-y\rVert^2$。对标签上的对称整数表 $A$ 和格点上的对称整数表 $B$，记

$$
F_{A,B}(p,q)=\sum_{i,j\in L} A(i,j)B(p(i),q(j)),
\qquad Q_{A,B}(p)=F_{A,B}(p,p).
$$

由于 $D(x,x)=0$，有序和 $Q_{W,D}(p)$ 的对角项为零，每对不同标签贡献两次，故 $Q_{W,D}(p)=2S(p)$。整数中可以消去因子 $2$。

写 $W^g(i,j)=W(g(i),g(j))$ 和 $D^h(x,y)=D(h(x),h(y))$。在变换后的有序和里把两个求和下标分别换成 $g(i),g(j)$，得到

$$
Q_{W,D}(h\circ p\circ g^{-1})=Q_{W^g,D^h}(p).
$$

题设左侧因此等价于

$$
Q_{W^g,D^h}(p)=Q_{W,D}(p)\quad\text{对每个双射 }p\colon L\to C. \tag{1}
$$

若 $W^g$ 与 $W$ 的非对角项相同且 $D^h=D$，则上式逐项成立。这就证明了充分性。下文固定 $g,h$，假设 (1)，证明必要性。

## 2. 两次交换给出的约束

定义四项差

$$
\Delta A(i,j,k,l)=A(i,k)-A(i,l)-A(j,k)+A(j,l).
$$

先考虑任意两张对称表 $A,B$，省略 $F,Q$ 的下标。令 $s$ 交换不同标签 $i,j$，用 $ps$ 表示 $p\circ s$。记 $u_m=A(i,m)-A(j,m)$，$v(x)=B(p(i),x)-B(p(j),x)$。在 $F(p,q)-F(ps,q)$ 中，按第一下标求和时只剩下 $i,j$ 两行，差为 $\sum_m u_m v(q(m))$。又因两张表对称，$F(p,q)=F(q,p)$。在 $Q(p)-Q(ps)$ 中插入 $F(ps,p)$，两次应用刚才的等式即得

$$
Q(p)-Q(ps)=\sum_m u_m\big(v(p(m))+v(p(s(m)))\big). \tag{2}
$$

设 $i,j,k,l$ 互异，$t$ 交换 $k,l$。把 (2) 在 $p$ 和 $pt$ 处相减。由于 $t$ 固定 $i,j$，函数 $v$ 相同。由于 $s$ 固定 $k,l$，仅 $m=k,l$ 两项留下，差为 $2(u_k-u_l)(v(p(k))-v(p(l)))$。所以

$$
Q(p)-Q(ps)-Q(pt)+Q(pts)
=2\Delta A(i,j,k,l)\,\Delta B(p(i),p(j),p(k),p(l)). \tag{3}
$$

任取互异标签 $i,j,k,l$ 和互异格点 $a,b,c,d$。令 $p$ 把这四个标签依次送到指定的四个格点。剩余的标签与格点数量相等，可用任意双射补全 $p$。在 (1) 的两边同时应用 (3)，消去 $2$ 得

$$
\Delta W^g(i,j,k,l)\,\Delta D^h(a,b,c,d)
=\Delta W(i,j,k,l)\,\Delta D(a,b,c,d). \tag{4}
$$

取 $(i,j,k,l)=(g^{-1}(1),g^{-1}(2),g^{-1}(3),g^{-1}(4))$。四个标签存在且互异，并且 $\Delta W^g(i,j,k,l)=1-1-1+2=1$。令 $r=\Delta W(i,j,k,l)\in\mathbb Z$。展开平方可知 $\Delta D(a,b,c,d)=-2(a-b)\cdot(c-d)$，故

$$
(h(a)-h(b))\cdot(h(c)-h(d))=r(a-b)\cdot(c-d). \tag{5}
$$

同一个 $r$ 适用于所有满足 $\{a,b\}\cap\{c,d\}=\varnothing$ 的两对格点。若 $a=b$ 或 $c=d$，两边直接为零。这里仅要求两对格点无公共端点，线段内部可以相交。要在 (5) 中让第二对等于第一对，还需论证。

## 3. 从无公共端点的两对格点恢复全部距离

### 3.1 保持差向量相等的关系

若向量 $(u,v)$ 与集合 $T\subseteq C$ 中任意两点的差都正交，且 $|T|>n$，则 $u=v=0$。确实，若 $u\ne 0$，两个纵坐标相同的点还必须具有相同的横坐标，于是 $T$ 至多有 $n$ 个点。若 $v\ne 0$，交换坐标得到同一矛盾。

设 $a-b=c-d$，这里允许端点重合。删去 $a,b,c,d$，把余下格点经 $h$ 映成集合 $T$。由双射性，

$$
|T|\ge n^2-4>n\qquad(n\ge 3).
$$

对任意两个未删去的格点 $x,y$，将 (5) 分别用于 $(a,b,x,y)$ 和 $(c,d,x,y)$。右侧相等。因此 $(h(a)-h(b))-(h(c)-h(d))$ 与 $T$ 中所有两点差正交。上面的观察给出

$$
a-b=c-d\quad\Longrightarrow\quad h(a)-h(b)=h(c)-h(d). \tag{6}
$$

这里使用 (5) 时，$x,y$ 都在被删去的端点之外。整个推导允许 $r=0$。

### 3.2 用另一行和另一列补出平方长度

任取 $a=(a_1,a_2)$、$b=(b_1,b_2)$，令 $m=(b_1,a_2)$。选一行 $\rho\notin\{a_2,b_2\}$ 和一列 $\sigma\notin\{a_1,b_1\}$，当 $n=3$ 时也能做到。取

$$
u=(a_1,\rho),\quad v=(b_1,\rho),\qquad
w=(\sigma,a_2),\quad z=(\sigma,b_2).
$$

于是 $u-v=a-m$，$w-z=m-b$。两对 $(u,v)$、$(w,z)$ 各自都避开 $a,b$。由 (6)，

$$
h(a)-h(b)=(h(u)-h(v))+(h(w)-h(z)).
$$

将等式两边分别与 $h(a)-h(b)$ 作内积，右侧的两个内积都可用 (5)。因此

$$
\begin{aligned}
D(h(a),h(b))
&=r(a-b)\cdot(u-v)+r(a-b)\cdot(w-z)\\
&=r(a-b)\cdot(a-b)=rD(a,b).
\end{aligned} \tag{7}
$$

即使 $a,b$ 在同一行或同一列，退化的那一对也已由 (5) 覆盖。取 $a=(0,0), b=(1,0)$，由 (7) 知 $r=D(h(a),h(b))\ge 0$。再将 (7) 用于这两个格点的逆像，得到 $1=rD(h^{-1}(a),h^{-1}(b))$。由于 $r$ 是非负整数且整除 $1$，只能有 $r=1$。这证明了 $D^h=D$。

## 4. 消去标签表的误差

令 $A=W^g-W$。这是对称表。由 (1) 和 $D^h=D$，

$$
Q_{A,D}(p)=0\quad\text{对每个布局 }p. \tag{8}
$$

**第一步，固定两行时，其余列上的行差相同。** 任给四个互异标签 $i,j,k,l$，把它们依次置于 $(0,0),(1,0),(0,1),(1,1)$。这四个格点的距离四项差为 $-2$。把 (3) 用于 (8)，得到 $\Delta A(i,j,k,l)=0$。固定 $i\ne j$，任意两个其余列上的行差因此相同。记这个共同值为 $t$，即

$$
A(i,m)-A(j,m)=t\qquad(m\notin\{i,j\}). \tag{9}
$$

**第二步，这个行差为零。** 定义 $R(x)=\sum_{y\in C}D(x,y)$。令 $x_0=(0,0), x_1=(1,0), x_2=(2,0)$。展开平方可见，每个格点 $y$ 都满足

$$
D(x_0,y)-2D(x_1,y)+D(x_2,y)=2.
$$

求和得 $R(x_0)-2R(x_1)+R(x_2)=2n^2>0$，所以可选 $x,y$ 使 $R(x)\ne R(y)$。由 $x\ne y$ 可补全一个布局 $p$ 使 $p(i)=x,p(j)=y$。在 (2) 中取 $B=D$。当 $m=i$ 或 $m=j$ 时，括号中的和都是

$$
D(x,x)-D(y,x)+D(x,y)-D(y,y)=0.
$$

因此 (2) 中的每个 $u_m$ 都可以用 (9) 里的 $t$ 代替，完全不需要控制 $A(i,i)$ 或 $A(j,j)$。由于 $p,ps$ 都是双射，结合 (8) 得

$$
0=Q_{A,D}(p)-Q_{A,D}(ps)=2t(R(x)-R(y)).
$$

从而 $t=0$。这对任意两行成立。

**第三步，唯一剩下的常数也为零。** 固定列 $m$，对任意两个异于 $m$ 的行标用 (9) 和 $t=0$，可见该列的全部非对角项相同。由对称性，第 $i$ 列与第 $j$ 列的常数在 $A(j,i)=A(i,j)$ 处相等，故有一个公共常数 $c$。任取布局，由 (8) 及距离对角为零，

$$
0=c\sum_{x\in C} R(x).
$$

所有 $R(x)$ 非负，且至少两个不等，所以总和严格为正，得到 $c=0$。于是对一切 $i\ne j$，$W(g(i),g(j))=W(i,j)$。与第 3 节合并即得必要性，定理得证。

## 5. 形式化对应

[主定理](src/R1Main.lean#L10)直接写出了 `Delacorte.AllOrders` 的命题。取任意自然数 $n$ 并假设 $3\le n$，这恰好覆盖题设的全部整数阶数。先量化 $g,h$，再在 `Delacorte.Paired` 内量化所有布局 $p$。`Delacorte.Label n` 是 `Fin (n * n)`，下标 $i$ 对应正标签 `i.val + 1`，次序保持。`Delacorte.Cell n` 是 `Fin n × Fin n`。格点坐标在相减前转成整数。`Delacorte.Layout n` 是从标签到格点的等价映射，`(g.symm.trans p).trans h` 表示 $h\circ p\circ g^{-1}$。`Delacorte.score` 直接取 $i<j$ 的项。

| 位置 | 证明的内容 | Lean 声明 |
|---|---|---|
| [定义与第 1 节](src/R1Defs.lean) | 原分数、双倍有序和、下标换元、充分性 | `Delacorte.value_eq_twice`、`Delacorte.change_layout`、`Delacorte.paired_iff_value`、`Delacorte.sufficient` |
| [第 2 节](src/R1Swap.lean) | 一次和两次交换、四点布局、乘积等式与 (5) | `Delacorte.single_swap`、`Delacorte.mixed_swap`、`Delacorte.arrange_four`、`Delacorte.compare_rect`、`Delacorte.cross_law` |
| [第 3 节](src/R1Geometry.lean) | 删点后的方向检验、(6)、(7)、比例为一 | `Delacorte.grid_test`、`Delacorte.transport_diff`、`Delacorte.scale_distance`、`Delacorte.recover_distance` |
| [第 4 节](src/R1Labels.lean) | 行和不全相等、四项差消失、行差消失、非对角误差消失 | `Delacorte.unequal_rows`、`Delacorte.zero_rect`、`Delacorte.zero_slope`、`Delacorte.zero_entries`、`Delacorte.recover_gcd` |
| [整条等价式](src/R1Main.lean) | 第 2、3、4 节给出左推右，第 1 节给出右推左 | `Delacorte.paired_symmetry` |

在配有 Mathlib 的 Lean 4.33.1 环境中，按 `R1Defs`、`R1Swap`、`R1Geometry`、`R1Labels`、`R1Main` 的顺序编译 `src/` 下同名文件即可。证明没有引入任何固定阶数的证书。`Delacorte.PreservesGCD` 只约束不同标签，`Delacorte.PreservesDistance` 包含所有格点对。

## 6. 前作与本文范围

- [AZSPCS 的 Delacorte Numbers](https://azspcs.com/Contest/DelacorteNumbers) 和 [OEIS A261177](https://oeis.org/A261177/internal) 给出计分背景。这里研究全布局函数的对称性，不计算极值或轨道数，也不主张解决 [A261177 的极值归约](https://github.com/lefttosolve2/open-math-agents/blob/7348487b2003144d31b916568e865e5c0d6fa0d8/reductions/oeis-a261177.R1.lean)。
- 已有 [`DelacorteSymmetry.lean` 的固定公开版](https://gist.github.com/Magicalliuning/9d1c9ce13c91f859c1a8efb8acffc89c/594c585f089339b71b0fedaf36aebcd752ac400e) 和 [ddanila 的 `score_transport`](https://github.com/ddanila/lefttosolve/blob/f8e0db9143e88294edb8a40b2ca21ef948d97a10/problems/a261177/Symmetry.lean#L43-L53) 涉及给定格点对称或等距映射时的保分。另有 [JinkaiLiu 的七阶标签分类](https://github.com/JinkaiLiu/delacorte-seven/blob/2bca0ea1092a0763828078d28a606e80d82a1aec/research/LabelSymmetry.lean)。既有研究稿 `GcdLabelSymmetry.classify` 对任意标签数从非对角逐对保持出发分类。这些结果与正向保分均作为前作。
- 既有研究稿 `DisjointSwapScore.mixed`、`DisjointSwapScore.distance_delta` 已给出一般不交交换公式和距离四项差公式。六阶稿 `DelacortePaired.proportional`、`DelacortePaired.coeff_sign` 已利用四项差限制比例，`DelacortePairedClass.independent` 与 `DelacorteBoardSymmetries.separate` 已完成六阶分离，使用了固定大小的宽度表。本文为衔接一次交换和两次交换，重新推导 (2)、(3)，不把 (3) 或六阶结论计作本文增量。所引研究稿按模块和声明定位，本文的证明不依赖读者取得这些文件。
- 一般背景包括 [Punnen 与 Kabadi 关于二次指派可线性化的定理 13、14](https://optimization-online.org/wp-content/uploads/2011/11/3255.pdf#page=9)及 [Kondor 的图相关函数分解 (3.8)](https://people.cs.uchicago.edu/~risi/papers/KondorSODA10.pdf)。式 (1) 比较两个乘积型目标。仅有 (4) 仍须处理比例和四项差看不见的加性项。
- 本文相对上述六阶方法的增量是对每个 $n\ge3$ 统一恢复两张表。第 3 节先删去至多四个格点，再把水平与竖直分量分别平移到另一行、另一列，恢复全部距离，第 4 节用距离行和的二阶差及原分数恢复非对角权重。本文不另行分类格点等距群，不作首创性声明。研究和 Lean 形式化使用了 AI 辅助。
