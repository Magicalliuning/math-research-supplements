# 双 qutrit 的三条双特征值射线

本文给出可复核的数学归约，形式化范围另见 README.md。记 $p=4,5,6$ 为高特征值重数，$k=9-p$ 为互补投影的秩。研究对象为

$$
\rho_t(P)=\frac{I+tP}{9+pt},\quad P=P^*=P^2,\quad {\rm rank}(P)=p,\quad t\ge0 .
$$

同秩正交投影构成一个酉轨道，正比例缩放不改变 PPT 或可分性。本文用 $\zeta_p$ 表示相应射线及其阈值。可分锥由 $A\otimes B$ 的非负有限和生成，其中两个因子均半正定。

**来源。** 三条端点见 Shiyun Peng 的[双特征值预印本](https://hexagonmath.org/2612.04720)，其[数据与 LaTeX 原档 v1.0.0](https://doi.org/10.5281/zenodo.25440494)发表于 2026-12-20。本文使用其中的乘子、网格和解析思路，另作推导及实现。下面的有限校验程序不运行原档内的 Python 程序。秩六还有一条经修正、以 Lean 实现的独立解析证明，见 SIX.md。这里不主张端点优先权，也没有推断任意谱的 APPT 与绝对可分性等价。

## 1. 精确上界和反向见证

令 $Q=I-P$，于是 $I+tP=(1+t)I-tQ$。记 $\Gamma$ 为一个因子的转置。两个选择相差全转置，半正定性相同。将单位向量的 Schmidt 系数记作 $x\ge y\ge z\ge0$，令 $H$ 是该纯态投影的偏转置。九个特征值为 $x^2,y^2,z^2,\pm xy,\pm xz,\pm yz$。由重排，$\operatorname{tr} HQ$ 的最大值为前 $k$ 项和。对任意未归一化的 $x,y,z$，要求 $t$ 乘以下式不超过 $(1+t)(x^2+y^2+z^2)$ 即可。

| $p$ | 前 $k$ 项和 | 充要标量条件 | 边界 |
|---|---|---|---|
| 4 | $x^2+y^2+xy+xz+yz$ | $2+t-2t^2\ge0$ | $(1+\sqrt{17})/4$ |
| 5 | $x^2+y^2+xy+xz$ | $4+4t-2t^2-t^3\ge0$ | $t^3+2t^2-4t-4=0$ 的唯一正根 |
| 6 | $x^2+xy+\max(y^2,xz)$ | $2-t\ge0$ | $2$ |

前两行分别对 $2(1+t)z-t(x+y)$ 和 $2y-tx,\,2(1+t)z-tx$ 配方即可。第三行对 $y^2$ 分支用 $(x-y)^2+3z^2\ge0$，对 $xz$ 分支用 $(x-y-z)^2+(y-z)^2+y^2+z^2\ge0$。根隔离和符号证明在 lean/Threshold.lean。

为检验必要性，令 $Q$ 投影到下列对称基向量的张成空间。用 $ij$ 简记 $(|ij\rangle+|ji\rangle)/\sqrt 2$，对角记号 $ii$ 表示 $|ii\rangle$。

| $p$ | $Q$ 的正交基 | 检测 $(I+tP)^\Gamma$ 的对角向量系数 |
|---|---|---|
| 4 | $00,11,01,02,12$ | $(1+t,1+t,t)$ |
| 5 | $00,11,01,02$ | $(2(1+t),t(1+t),t)$ |
| 6 | $00,11,01$ | $(1,1,0)$ |

越过相应端点时，表中向量给出的二次型严格为负。该证据是越界后违反 PPT 的投影，不能用作 APPT 而不可分的见证。lean/Sharp.lean 对三个秩均证明了两个方向。

## 2. 将绝对可分性化为分块正见证的上界

记 $r$ 为所研究行的精确端点，$L=1+1/r$。用 $W$ 表示迹一 Hermitian 分块正算子，即所有乘积向量上的期望非负。需证明所有这样的 $W$ 和秩 $k$ 的正交投影 $Q$ 满足

$$u=\operatorname{tr}(WQ)\le L.$$

事实上 $\operatorname{tr}(W(I+rP))=1+r-ru$。迹一可分集合是单位乘积纯态的紧凸包，若结论不成立，严格分离得到 Hermitian 见证，因其在单位乘积态上严格为正，迹为正，可归一为一。该步骤见 lean/Hull.lean、Separation.lean 和 Dual.lean。低于端点的情形由与 $I$ 取凸组合得到。

记 $A=\operatorname{tr}_B W$，$C=W_{xy}=(x^*\otimes I)W(y\otimes I)$。局部边缘半正定。对任意酉矩阵的本征基 $e_i$，由分块正性

$$
|e_i^*Ce_i|^2\le(e_i^*W_{xx}e_i)(e_i^*W_{yy}e_i).
$$

用极分解与 Cauchy 不等式得 $\|C\|_1^2\le(x^*Ax)(y^*Ay)$。对坐标基 $x,y$ 求和可得 $T=\operatorname{tr} W^2\le1$，可行集合闭且有界，因此存在最大化对。lean/Nuclear.lean 的另一推导使用 $2\times3$ 的 PPT 可分性和部分等距极分解，直接给出以下所需的子式不等式。

在最大化对处可取 $Q$ 为前 $k$ 个谱向量的投影，故与 $W$ 对易。若 $u<L$ 已完成，以下设 $u\ge L$。固定 $Q$，将 $W$ 经 $(I+\varepsilon J)\otimes I$ 同余后再按迹归一，对任意 Hermitian $J$ 从两端变动实数 $\varepsilon$。一阶项为零且 $WQ=QW$，故 $\operatorname{tr}_B(WQ)=uA$。交换两因子有同一结论。令 $M=W^\Gamma$，则 $M$ 也是迹一分块正，且 $\operatorname{tr}M^2=T$。

对两者都有谱下限 $-1/2$。给定单位 Schmidt 向量 $v=\sum b_i|ii\rangle$，将 $(\sqrt{b_i}e^{i\theta_i})_i$ 与其复共轭的张量积所成的投影按相位平均，得到 $P_v+\sum_{i\ne j} b_i b_j |ij\rangle\langle ij|$。这里 $|ij\rangle$ 是普通乘积基，$b_i b_j\le 1/2$，遂有 $I+2P_v$ 可分。三次或更高次单位根的独立均匀相位即足够。又因负本征空间不含非零乘积向量，其维数至多四。等价地，四个复双线性式在 $\mathbb C^3\times\mathbb C^3$ 必有两因子均非零的公共零点。lean/Segre.lean 使用 Segre 锥的坐标环、素理想链和 Krull 高度定理证明此事实。

## 3. 四阶迹不等式

写 $\delta=1-T$，$F=\operatorname{tr}W^4$，$G=\operatorname{tr}M^4$。下证

$$
F+G\ \ge\ \frac{10}{9}T^2-2\delta^2+2c\max(\delta-c,0). \tag{1}
$$

令 $C_A=\operatorname{tr}_B W^2,\ D_A=A-C_A$。由压缩核范数界对第二个向量的坐标基求和，得 $D_A\succeq0$，迹为 $\delta$。对单位 $x$ 及 $E=P_x\otimes I$，利用驻点与 $2Q-I$ 酉，有

$$
(2u-1)^2(x^*Ax)^2=|\operatorname{tr} EW(2Q-I)|^2\le 3\operatorname{tr} EW^2 .
$$

最大化抛物线得 $D_A\preceq cI$，其中 $c\ge 3/[4(2u-1)^2]$。当 $\delta\le c$ 用非负谱，当 $c\le\delta\le2c$ 用向两端集中质量的凸性，当 $\delta\ge2c$ 用 $c\delta\le c^2+(\delta-c)^2$，合得

$$
\operatorname{tr}D_A^2\le\delta^2-2c\max(\delta-c,0).
$$

交换因子得到相同的 $B$ 侧估计。以下用有限四次矩代替积分。记 $\mathcal E f$ 为三个基向量上的值之和，加上 $f(1,s,t)$ 在 $s,t\in\{1,i,-1,-i\}$ 上的均值。展开可直接核对

$$
\mathcal E(\bar x_i x_j\bar x_a x_b)=
 [i=j][a=b]+[i=b][a=j].
$$

取两个独立的此类正泛函，对 $x,y$ 各做一次。用 $U_{ij}=W_{e_i e_j}$ 以及 $R_{ij,mn}=\operatorname{tr}(U_{ij}U_{mn}^*)$，令
$D_{ij,mn}=A_{im}A_{nj}-R_{ij,mn}$。在 $x\otimes\bar y$ 上，$D$ 的期望为
$d=(x^*Ax)(y^*Ay)-\|C\|_F^2$，故 $D$ 分块正。其迹为 $\delta$，边缘是 $D_A,D_A^\top$。记 $H_C=CC^*$。设奇异值为 $\sigma_i$，则 $d\ge 2\sum_{i<j}\sigma_i\sigma_j$，所以

$$
2\left((\operatorname{tr} H_C)^2-\operatorname{tr}H_C^2\right)\le d^2 .
$$

右侧期望等于 $\delta^2+2\operatorname{tr}D_A^2+\operatorname{tr}D^2\le2\delta^2+2\operatorname{tr}D_A^2$。最后一步用前面的分块正 Frobenius 界，未假设 $D$ 半正定。左侧两项各有四种配对，下表各行取和，次序无关。

| 被平均式 | 四项 |
|---|---|
| $(\operatorname{tr}H_C)^2$ | $T^2,\operatorname{tr}C_A^2,\operatorname{tr}C_A^2,\operatorname{tr}R^2$ |
| $\operatorname{tr}H_C^2$ | $\operatorname{tr}C_B^2,\operatorname{tr}C_B^2,F,G$ |

例如第一行的交叉项由 $\sum_j\operatorname{tr}(U_{ij}U_{mj}^*)=(C_A)_{im}$ 得到。第二行的非边缘项为 $\sum_{ijmn}\operatorname{tr}(U_{ij}U_{jm}U_{mn}U_{ni})$ 及将 $U_{ij}$ 换成 $U_{ji}$ 后的同一和。交换张量因子再应用一次，两个边缘差相消，每一侧都有 $\operatorname{tr}R^2\ge T^2/9$。代入 $D_A,D_B$ 的估计即为 (1)。

## 4. 纯度与最大特征值的有理比较

以下所有有限小数均为有理数。记 $\lambda=\lambda_{\max}(M)$。取下表的 $\ell\le L$，其中 $c$ 满足 (1) 所用条件。

| $p$ | $k$ | $\ell$ | $a$ | $b$ | $c$ |
|---|---|---|---|---|---|
| 4 | 5 | 1.78077 | 1 | 1 | 1 |
| 5 | 4 | 1.585 | 0.577351 | $7/12$ | $4/25$ |
| 6 | 3 | 1.5 | 0.408249 | $1/2$ | 1 |

将 $W$ 的降序谱分为前 $k$ 项、中间 $5-k$ 个非负项、末四项。设 $m=\ell/k,\ n=(1-\ell)/4,\ T_0=km^2+4n^2,\ d=T-T_0$。令前组均值为 $s=u/k$，离均差为 $z_i$，$V=\sum z_i^2$，$v=V+k(s^2-m^2)$，$h=u-\ell+\sum_{\rm mid} w_i\ge0$。展开即得

$$d=v+\sum_{\rm mid} w_i^2-2nh+\sum_{\rm last}(w_i-n)^2\ge v\ge0.$$

对前组有 $\sum z_i^4\le bV^2$。三元情形代入 $z_3=-z_1-z_2$ 得等式。四元情形用 Walsh 坐标，即 $(\alpha+\beta+\gamma,\alpha-\beta-\gamma,-\alpha+\beta-\gamma,-\alpha-\beta+\gamma)$，它遍历零和超平面。写 $S=\alpha^2+\beta^2+\gamma^2$，则 $V=4S$，四次和为 $4(S^2+4\sum_{\rm pairs}\alpha^2\beta^2)\le 28S^2/3$。五元用平方和的平方。于是

$$
\sum z_i^3=\sum z_i(z_i^2-V/k)
\le\sqrt{V\left(\sum z_i^4-V^2/k\right)}\le aV^{3/2}.
$$

前组四次和至多 $B(s,V)=ks^4+6s^2 V+4saV^{3/2}+bV^2$。这里可直接作有限差分。写 $\Delta=s^2-m^2\ge0$，则 $B(m,v)-B(s,V)$ 去除三次矩项后等于

$$
\Delta\big[4km^2+(bk^2-k)\Delta+(2kb-6)V\big]\ge0 .
$$

又 $m^2 v^3-s^2 V^3=\Delta V^2(3km^2-V)+m^2(3k^2\Delta^2V+k^3\Delta^3)\ge0$。这些符号只用 $V\le1-T_0$ 和表中有理常数。故前组可用 $B(m,v)$ 控制。

剩余谱的绝对值至多 $1/2$，因为四个正值超过 $1/2$ 会违反纯度上界。对末组使用
$w^4=n^4+4n^3(w-n)+(w-n)^2(w^2+2nw+3n^2)$。
括号至多 $1/4-n+3n^2\le6m^2$，线性和为 $2n^2(-2nh)$，且 $2n^2\le6m^2$。中组用 $w^4\le w^2/4\le6m^2w^2$。合得

$$
F\le U(T)=km^4+4n^4+6m^2d+4ma d^{3/2}+bd^2 .
$$

由 (1) 得 $G\ge V_*(T)=10T^2/9-2(1-T)^2+2c\max(1-T-c,0)-U(T)$。若 $\lambda\le q$，则 $G\le q^4+(T-q^2)^2$。确实，若 $\lambda^2\le T/2$，由于 $T\ge T_0>1/2$，所有谱值的平方均至多 $T/2$，所以 $G\le T^2/2$。否则隔离首项，将其余四次和放大为其平方和的平方，再用 $z^2+(T-z)^2$ 于 $z\ge T/2$ 上的单调性。

下表每个 $(T_*,q)$ 表示 $T\ge T_*$ 必有 $\lambda>q$。两边相减在 $1-c$ 切开后分段凹，只需验证端点严格正。src/spectral.py 用整数平方根构造分母 $10^{22}$ 的定向上界，检查平方包围并保留正余量，见 logs/spectral.log。

| $p$ | $(T_*,q)$ |
|---|---|
| 4 | $(T_0,.82)$ |
| 5 | $(T_0,.750),(.755,.780),(.788,.795),(.806,.801),(.821,.805),(.835,.808),(.847,.811),(.854,.813)$ |
| 6 | $(T_0,.810),(.902,.826)$ |

最后一对用细分。若除首项外模均至多 $.53$，则 $G\le q^4+.53^2(T-q^2)$。否则另一项大于 $.53$，余下七项平方和大于 $(.810+.53-1)^2/7>.016=g$。故余下八项可分为平方和均至少 $g$ 的两组，$G\le q^4+(T-q^2-g)^2+g^2$。这两界将 $\lambda^2$ 放大到 $q^2$ 均有效，因为 $2(.810)^2>\max(.53^2,1-g)$。对应差值仍然分段凹。

## 5. 为什么有理证书能到无理端点

把 $M$ 的顶向量局部酉变换至 $v_a=\sum_i a_i|ii\rangle/\|a\|$，其中 $a=(1,s,r')$，$0\le r'\le s\le1$。两边同时变换 $W,Q$，在偏转置的一侧使用复共轭酉矩阵。若 $\lambda=1$，因 $\operatorname{tr}M^2\le1$，已有 $W=H=(v_a v_a^*)^\Gamma$。第 1 节直接给 $u\le L$，包括等号。

其余情形设 $\lambda<1$。以下角帽区取 $X=W$。仅在最后一段且位于下表内区时改用外推

$$
X=H+\frac{1-\lambda_*}{1-\lambda}(W-H).
$$

| $p$ | $\lambda_*$ | 外推内区 |
|---|---|---|
| 4 | $.94$ | $r'\ge3/8$ |
| 5 | $.92$ | $s\ge5/8$ 且 $1/8\le r'\le1/2$ |
| 6 | $.90$ | $s\ge3/4$ 且 $r'\le1/8$ |

系数至少一，且 $\operatorname{tr}HQ\le L\le\operatorname{tr}WQ$，所以 $\operatorname{tr}XQ\ge L$。外推后 $\operatorname{tr}X=1$，$X^\Gamma v_a=\lambda_*v_a$。凡 $y^*\operatorname{diag}(a)x=0$，乘积 $x\otimes y$ 上 $H$ 期望为零，故 $X$ 在这些乘积上非负。**外推分支不使用 $X$ 与 $Q$ 对易、$X$ 整体分块正或任何纯度上界。** 这使得 SOS 只需排除与 $\lambda=1$ 分开的区域，$\ell$ 可以严格小于真正的 $L$。

## 6. 平均二次型和符号

写 $Y=X^\Gamma$，将迹约束齐次化为 $\operatorname{tr}X=\tau,\ \operatorname{tr}Q=k\tau$。实际取 $\tau=1$。在 $X,Q$ 同时按 $U\otimes U$ 作酉共轭并同时作逐项复共轭的平均下，检查

$$
10^{24}(\ell\tau^2-\operatorname{tr} XQ)+\sum_j u_j E_j-\sum_i y_i K_i,\qquad y_i\ge0 .\tag{2}
$$

$U$ 为对角相位，平均不改变目标或假设。若平均为正定，则零恒等式和非负测试迫使 $\operatorname{tr}XQ<\ell$，与上节冲突。所有次数及顺序可在 src/form.py 的 Form 和 src/verify.py 的 Verifier 阅读。

* $E_j$ 取 $Q^2-\tau Q$ 在行列局部指标多重集相同的 15 个位置的实部。角帽分支另加 $XQ-QX$ 的六个此类非对角实部。
* 在角帽区，按 src/verify.py 的 SCHEDULE 使用上节得到的纯度界和分段。对分母 $D=100$ 或 $1000$、$\lambda\in[l/D,h/D]$，令 $b$ 为给定整数中心，$u_b=\sum b_i|ii\rangle$。角帽半径整数 $0<j<R=10^{12}$ 满足 $R(b\cdot a)^2\ge(R-j)\|a\|^2\|b\|^2$。于是 $u_b$ 正交于顶方向的分量模平方至多 $\|b\|^2 j/R$。用 $[-1/2,h/D]$ 谱界知
$$
u_b^*(DY-l\tau I)(h\tau I-DY)u_b+\|b\|^2(l+D/2)(h+D/2)(j/R)\tau^2\ge0.
$$
第一项记为 $G_b(l,h)$。角帽另用两个因子次序的九项压缩缺陷和。外推分支取 $b$ 沿 $a$，$l=h=D\lambda_*$，仅用 $G_b(l,l)=0$。
* 对 $d\in\{0,1,2,4\}^3,\max d_i=4$，取 $x_i=\sqrt{d_i} e^{i\theta_i}$，$z=\operatorname{diag}(b)x$。用两个次序下 $2\,\mathcal E_\theta z^*\operatorname{adj}(X_{xx})z$ 之和。$z\ne0$ 时等于 $2\|z\|^2$ 乘 $z^\perp$ 上二阶压缩行列式再平均，非负。$z=0$ 时为零。$p=5,6$ 外推区的 $d=(0,0,4)$ 改用 $\operatorname{diag}(e_2)x$ 并乘 $\|b\|^2$，对应固定平面仍然允许。四次单位根相位已足以实现这一平均。代码用两个交错符号计算伴随子式，只保留两侧指标多重集相等的项。
* 余下测试是两个乘积期望的积。角帽下任意乘积均可。外推下使用不同基向量、$x=c e_i+p' e_j,\ y=p'b_j e_i-c b_i e_j$，或 $y=(\operatorname{diag}(b)x)\times v$。因实向量正交，所有这些选择均满足零乘积条件。相同对角相位同时作用于两个分量仍成立。特殊情形 $x=e_i+c e_2,v=e_i$ 时，可用 $y=(cb_0 e_2)\times v$，仍在第三个正交方向上。所有权重严格按数据顺序读取，允许乘子为零。

给每一矩阵元 $ij,ab$ 赋特征标 $e_i+e_j-e_a-e_b$，平均后只保留相反特征标之积。零特征标分实对称与虚反对称两块。其余对正负特征标统一方向，两份实块相同。本轮用迹消去 $X_{00,00}$ 和 $Q_{11,11}$，实空间维数为 $23+6+2\cdot66=161$。每组只需检查 11 个实对称块，共 744 个独立上三角整数系数。存储为二次型对称矩阵的两倍。非零特征标块无需重复存储其虚部副本。平均作用于测试式，没有假设待证矩阵本身具有这些对称性。

## 7. 连续区域如何由有限整数检查覆盖

**角帽。** 将 Schmidt 三角形按八分网格剖分，所有内区边界均沿网格。除最后一段跳过内区外，使用完整的 64 个小三角形。每个顶点计算所属角帽的位集。若三顶点在同一帽中，则整三角形在该帽中，这是去掉平方后线性函数支配范数的凸锥性。否则取三条边的精确有理中点四分，直到每个子片均确认。没有用离散采样替代全覆盖。

**外推。** 每个顶点的坐标为 $1024(1,s,r')$。按不同 $s$ 值切竖条，在没有内部顶点的条带上，截面上下端均仿射。按端点对排序，逐段核对上下界首尾相接、没有倒置并铺满内区。由闭性包括边界。将第 6 节测试用 $\|b\|^2$ 补成公共次数 $m$，$p=4$ 取 2，$p=5,6$ 取 4。记顶点 $p_j$ 的乘子所给矩阵为 $B_j$，检查

$$
\sum_{j=0}^2 t_j B_j\Big(\sum_{i=0}^2 t_i p_i\Big),\qquad t_i\ge0,\quad \sum t_i=1 .
$$

乘子仿射插值保持符号。用仿射坐标 $(1,i,j),\,i+j\le m$ 作二维 Newton 插值，并逐单项式验证逆矩阵。恢复齐次系数后给每个因子分配顶点，用对称极化取出 $m+1$ 次各系数。精确比例因子均正。相同顶点多重集只查一次。每个系数正定且总有一个单项式严格正，从而全片正定。

**正定性。** 两套算法均从反端消元。第一套对正主元 $p$ 和余块 $B$，将 $B-vv^\top/p$ 逐项向下取整，再从剩余的 $n$ 阶对角减 $n-1$。精确余块减该整数下界为对角占优半正定，故这是保守充分检验。第二套用 Bareiss 恒等式算全套反向顺序主子式，逐除法检查余数零，主子式全部严格正。第三次重放对源码和输入逐层设定整型检查，并核对遍历顺序中的矩阵数据 SHA-256。

| $p$ | 角帽 | 外推三角形 | 外推不同系数组 | 总组数 | 正定块数 |
|---|---|---|---|---|---|
| 4 | 454 | 1831 | 8991 | 9445 | 103895 |
| 5 | 1000 | 869 | 12102 | 13102 | 144122 |
| 6 | 337 | 128 | 1681 | 2018 | 22198 |

**独立交叉检查。** src/evaluate.py 另用一元 Laurent 多项式提取常数项和 $\mathbb Z[i,\sqrt2]$ 上的四阶带边行列式直接求值，覆盖一般、零分量与重合分量的九组确定性输入。它是公式级回归检查。全量正定验证以 src/verify.py、fiber.py 和相应日志为准。src/negative.py 在内存中注入错误乘子、漏格、重复格、非正主元及错误谱参数等，核对拒绝路径。

由 (2) 的严格正定性，$\lambda<1$ 时不存在假设的最大化对。剩下 $\lambda=1$ 的情形已由第 1 节处理。故三行均有 $u\le L$，从而端点绝对可分。$\square$
