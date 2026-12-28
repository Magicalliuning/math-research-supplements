# 哪些固定投影恰好在绝对端点触边

记 $p\in\{4,5,6\}$，$k=9-p$，$r$ 为 bounds.tsv 的对应端点。固定秩 $p$ 的正交投影 $P$，记 $A_t=I+tP$，$\rho_t=A_t/(9+pt)$。$\Gamma$ 转置第一个因子。这里先固定 $P$ 考察单条路径，最后再对全部 $P$ 取最坏情形。

公开依据为 Shiyun Peng [原稿及数据](https://doi.org/10.5281/zenodo.25440494) 中 `papers/two-level/main.tex` 的极值分类。这里将该分类直接写成固定投影的判据，附上局部酉、核、秩和支撑唯一性的形式化证明。

## 1. 一组固定的精确见证

下表的 $Q_*$ 是给定对称基的正交投影，$P_*=I-Q_*$。记 $ii=|ii\rangle$，$ij=(|ij\rangle+|ji\rangle)/\sqrt2$（$i\ne j$）。最后一列给出 $d=\sum_i s_i|ii\rangle$ 的系数。**一行只需一个向量，固定使用端点 $r$，无需随测试参数 $t$ 改变。**

| $p$ | $r$ | $Q_*$ 的正交基 | $s$ |
|---|---|---|---|
| 4 | $(1+\sqrt{17})/4$ | $00,11,01,02,12$ | $(1+r,1+r,r)$ |
| 5 | $r^3+2r^2-4r-4=0$ 的唯一正根 | $00,11,01,02$ | $(2(1+r),r(1+r),r)$ |
| 6 | $2$ | $00,11,01$ | $(1,1,0)$ |

取 $v=d/\|d\|$，$W_*=(vv^*)^\Gamma$。它是迹一分块正见证。逐行均有

$$
(I+rP_*)^\Gamma v=0,\qquad
\operatorname{tr}(W_*Q_*)=1+\frac1r,\qquad
\operatorname{tr}\!\left(W_*\frac{I+tP_*}{9+pt}\right)=\frac{1-t/r}{9+pt}.
$$

因此端点取零，$t>r$ 时严格为负。这个 $P_*$ 就是越过绝对 PPT 端点后的显式 NPT 例。结合端点可分性，对所有迹一分块正 $W$ 和秩 $k$ 投影 $Q$ 都有 $\operatorname{tr}(WQ)\le1+1/r$，故表中见证确实达到最优值。

[certificates/tangent.json](certificates/tangent.json) 给出 $2P_*$ 的逐项整数矩阵、$s$ 的升幂系数、定根区间、核等式商多项式和主子式计数。[src/tangent.py](src/tangent.py) 在 $\mathbb Q[r]$ 中对根多项式取余，再用有理区间 Horner 运算证明非零余式的符号。每个 $2(I+rP_*)^\Gamma$ 的 511 个非空主子式均非负，九阶为零，至少一个八阶严格正，因而偏转置秩恰为 8。这个计算不依赖外部乘子。见 Python 日志 和 [Lean 恒等式](lean/Tangent.lean)。

## 2. 固定投影的完整判据

对上述每个 $(p,r)$，以下四件事等价。

1. 对每个 $t>r$，$A_t$ 不可分。
2. 对每个 $t>r$，$A_t$ 不满足 PPT。
3. $A_r^\Gamma$ 有非零核。
4. 存在三阶酉矩阵 $U,V$，使 $(U\otimes V)^*P(U\otimes V)=P_*$。

满足时，核恰为一维，支撑 $A_r$ 的迹一分块正见证唯一，由核中任一单位向量 $v$ 给出 $(vv^*)^\Gamma$。其余固定投影都存在某个 $t>r$ 仍然可分，由凸性可覆盖中间的全部参数。这与整个酉轨道的阈值 $r$ 相容。本判据不判定那些投影在更大参数上的 PPT 与可分阈值是否相等。

### 为何有核的投影只形成一个局部酉轨道

把核中单位向量作 Schmidt 分解，经相应局部基变换后写为 $x|00\rangle+y|11\rangle+z|22\rangle$，其中 $x\ge y\ge z\ge0$，$x>0$。偏转置侧对变换取共轭。把变换后的 $I-P$ 记作 $B$，其与纯态偏转置的配对记作 $S$。核条件给出 $rS=(1+r)(x^2+y^2+z^2)$，所以 [PROOF.md 第 1 节](PROOF.md) 的谱重排和配方必须同时取等。

- $p=4$ 时 $x=y$，$2(1+r)z=r(x+y)$，故 $0<z<y$。
- $p=5$ 时 $2y=rx$，$2(1+r)z=rx$，故 $0<z<y<x$。
- $p=6$ 时 $x=y$，$z=0$。若取 $xz$ 而非 $y^2$ 的分支，取等将强迫 $x=y=z=0$。

记 $a,b,c$ 为 $B$ 在 $00,11,22$ 上的对角元，$d,e,f$ 分别为 $01,02,12$ 这三对普通乘积基上 $B_{ij,ji}+B_{ji,ij}$ 的实部。这里保留符号。由 $0\preceq B\preceq I$ 有 $a,b,c\in[0,1]$，$d,e,f\le1$，各交叉和至多为对应两个乘积基的对角元之和。于是
$$
a+b+c+d+e+f\le k,\qquad S=ax^2+by^2+cz^2+dxy+exz+fyz .
$$
秩四以 $z^2$ 为基准，所有入选系数超出基准至少 $yz-z^2>0$。秩五以 $yz$ 为基准，入选系数超出它至少 $\min(y^2-yz,xz-yz)>0$。秩六只剩 $a,b,d$。代入取等式可得各行入选变量的和分别至少为 $5,4,3$，而它们各自最多为一。由对称向量的直接展开，$\operatorname{tr}(BQ_*)$ 不小于入选变量之和。因此
$$\|B-Q_*\|_F^2=2k-2\operatorname{tr}(BQ_*)\le0.$$
故 $B=Q_*$。反方向从第 1 节的核向量作局部酉变换即可。这个分类只用纯内核的代数和谱论证明，见 [EqualShape](lean/EqualShape.lean)、[Signed](lean/Signed.lean)、[Readings](lean/Readings.lean)、[Saturation](lean/Saturation.lean) 和 [LocalClass](lean/LocalClass.lean)。

### 为何可分边界也由同一条件刻画

设 $W$ 为迹一分块正算子，$\operatorname{tr}(WA_r)=0$。则 $\operatorname{tr}(W(I-P))=1+1/r$ 已达到全局最大。只对优化投影重选一个与 $W$ 对易的谱投影，保留原 $W$。若 $\lambda_{\max}(W^\Gamma)<1$，则又落在角帽或内区外推的排除范围。此时必须确保有理目标比取等值严格小。秩四、五由根隔离直接得到严格差。秩六把有限检查用的目标从 $1.5$ 降到 $149999/100000$，极值的谱估计仍使用 $1.5$。这只发生在排除非纯见证的分支，不改变实际最优值。两个整数后端重验了全部 2,018 组，见 strict6_python.log。[LevelSix.lean](lean/LevelSix.lean) 在 $T\ge.902$ 时细分第二特征值，用
$$
d\sqrt d\le .434d-.08(1-T),\qquad d=T-13/16
$$
消去根式。它来自 $\sqrt d\le .434-(1-T)$ 与 $d\ge.08$。见 [SplitG6](lean/SplitG6.lean)、[RigidSix](lean/RigidSix.lean)。

故 $\lambda_{\max}(W^\Gamma)\ge1$，而 $\operatorname{tr}W^2\le1$，于是 $W^\Gamma=vv^*$，$v$ 为单位向量。由 $\operatorname{tr}(WA_r)=0$ 和 $A_r^\Gamma\succeq0$ 得 $A_r^\Gamma v=0$。若有两个这样的见证，它们的中点也满足相同条件，其平方迹为一。由平行四边形恒等式和两个端点平方迹至多一，可知两见证相等。任一单位核向量都给出一个见证，因此非零核是一条复直线。

最后，所有迹一分块正 $W$ 的集合紧。取使 $a=\operatorname{tr}(WP)$ 最小的 $W$。若 $1+ra>0$，总能找到某个 $t>r$ 使 $1+ta\ge0$，对偶分离遂保证 $A_t$ 可分。因此若刚过 $r$ 即不可分，必有取等见证，继而有核。反过来有核时，用核向量构造的见证在所有 $t>r$ 处给出负值，于是 PPT 已失败。

通用论证见 [Tight](lean/Tight.lean)、[Rigid](lean/Rigid.lean)、[Uniqueness](lean/Uniqueness.lean)、[KernelLine](lean/KernelLine.lean)、[LocalRay](lean/LocalRay.lean)。[AllFaces](lean/AllFaces.lean) 将三行结论合并为 `Wave.fixed_threshold`、`Wave.beyond_elsewhere` 和 `Wave.at_most_one`。这里排除一般投影的非纯取等见证用到了全量有限证书，信任范围见 [LEAN.md](LEAN.md)。

## 3. 有核时的直接证明

[DirectKernel](lean/DirectKernel.lean) 逐行证明标准投影的核向量仅有 $ii$ 坐标。其 $00$ 坐标一旦为零，另两个坐标也必为零。因此解空间至多一维，结合显式核向量得到精确维数。[ExactRank](lean/ExactRank.lean) 证明局部酉传递后临界偏转置秩恰为 8，其他投影在同一 $r$ 的偏转置秩恰为 9。对任意秩的固定正交投影，还有
$$
 I+tP\text{ 满足 PPT}\quad\Longleftrightarrow\quad
 1+t\,\lambda_{\min}(P^\Gamma)\ge 0,\qquad t\ge 0 .
$$
所以从固定 PPT 区间停止于 $r$ 到局部酉分类的整个论证只需标准公理。

[ContactFace](lean/ContactFace.lean) 进一步给出纯内核结论。固定投影一旦在 $r$ 达到 PPT 边界，就有 [12、10、9 项的乘积分解](PRODUCTS.md)、偏转置精确秩和唯一迹一支撑见证。[相切球](CONTACT.md) 的定量估计直接证明唯一性，不再需要对该投影运行 SOS 排除。


## 4. 离开临界轨道以后

[显式区间判据](INTERVALS.md) 对全部固定投影给出一小段可实际使用的延伸范围。该段内只需判断偏转置的最小特征值，就可同时决定可分性。若只要求实现指定的停止参数，则[可调投影构造](TILTED.md) 覆盖从绝对端点起的所有有限实数，并同时给出截止处的短分解和越界见证。
