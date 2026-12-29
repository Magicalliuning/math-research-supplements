# 从三条射线到邻域

Shiyun Peng 的[原稿](https://doi.org/10.5281/zenodo.25440494)（`papers/two-level/main.tex`，第 16–18 页）已给出局部稳定性、受限乘积向量上的严格迹引理及定性谱邻域。这里针对三条射线重新推导，用七个相位取代原稿的高斯平均，并在 Lean 里用紧集投影实现闭集论证。这条证明只给出半径的存在性。球的最优半径见 [CONTACT.md](CONTACT.md)，那里的球只沿一个法向内切，和这里的双侧邻域不同。

## 1. 结论

设 $p=4,5,6$，$r=r_p$。存在 $\varepsilon>0$，使对任意 $0\le t\le r$ 和任意秩 $p$ 正交投影 $P$，如果密度矩阵 $\sigma$ 满足
$$
 \|\sigma-\rho_t(P)\|_F<\varepsilon,\qquad \rho_t(P)=(I+tP)/(9+pt),
$$
则 $\sigma$ 的每个酉共轭只要满足 PPT 就可分。特别地，在这些谱的一个邻域内，绝对 PPT 与绝对可分等价。拟比较的谱可以有九个不同的特征值。把三个闭线段的常数取最小值即可使用同一 $\varepsilon$。对谱取欧氏距离时只需将两个谱按相同顺序放在同一基下。

下面给出证明。先证明一个不涉及射线参数的引理。$\Gamma$ 表示第一因子偏转置。所有向量在复数域上。

## 2. 约束乘积向量上的严格迹引理

令 $v=\sum_i a_i|ii\rangle$ 是单位向量，$a_0,a_1>0$，$a_2\ge0$。设 $H$ 为非零 Hermitian 算子，$Hv=0$，并且
$$
 (x\otimes y)^*H(x\otimes y)\ge0
 \quad\text{只要}\quad \sum_i a_i x_i y_i=0 . \tag{3}
$$
则 $\operatorname{tr}H>0$。这里不要求 $H$ 在全部乘积向量上非负。

### 先排除负迹

记 $C_{ij}=H_{ii,jj}$，$b_{ij}=H_{ij,ij}$ 对 $i\ne j$，另置 $b_{ii}=0$。有 $Ca=0$ 及 $b_{ij}\ge0$。对七次单位根取 $D_\omega=\operatorname{diag}(1,\omega,\omega^3)$。将乘积向量变为 $D_\omega x\otimes\overline{D_\omega}y$ 后平均。因三个指数的六个非零有序差模 7 互异，只有对角子空间上的块 $C$ 和其余对角元保留下来。若 $w_i=x_i y_i$，平均值为
$$
 w^* C w+\sum_{i\ne j} b_{ij}|x_i|^2|y_j|^2. \tag{4}
$$
约束 (3) 在此变换下保持。先取 $x=(1,1,1),y=w$，其中 $w\perp a$。于是 $C+\operatorname{diag}(\sum_i b_{ij})$ 在 $a^\perp$ 上半正定。取它在该子空间的迹，并交换 $x,y$ 另算一次，得到
$$
 \operatorname{tr}H\ \ge\ \sum_{i\ne j} b_{ij}a_j^2,\qquad
 \operatorname{tr}H\ \ge\ \sum_{i\ne j} b_{ij}a_i^2 .
$$
若 $\operatorname{tr}H\le0$，则所有 $b_{ij}=0$，因为 $a_i,a_j$ 不会同时为零。又 $C$ 在 $a^\perp$ 上半正定，$Ca=0$ 且迹为零，故 $C=0$。此时 (4) 等于零，而每个被平均项都非负，所以 (3) 的期望恒为零。

### 再排除非零的零迹算子

对任意 $x,y$，置
$$
 q(x,y)=x\otimes\big(a_0 x_0 y-(\sum_i a_i x_i y_i)e_0\big).
$$
它总满足约束。由上段，$q(x,y)^*Hq(x,y)=0$。固定 $x$，对 $y$ 用复极化，得 $q(x,y)^*Hq(x,z)=0$。把 $x$ 换成 $x+\omega u$，所得 Laurent 多项式的指数在 $[-2,2]$，故其二次项恒为零，这一项是 $q(x,y)^*Hq(u,z)$。也可以对复参数的实、虚部直接提取二次项。

这些 $q(x,y)$ 张成 $v^\perp$。具体地，若线性泛函 $L$ 消去所有 $q$，写 $L_{ij}=L(e_i\otimes e_j)$。取 $y=e_j$，$j=1,2$，则
$$
 a_0 x_0 \sum_i L_{ij}x_i = a_j x_j\sum_i L_{i0}x_i .
$$
用 $j=1$ 及 $x_0=0$ 得 $L_{10}=L_{20}=0$。随后 $L_{ij}=[i=j]a_j L_{00}/a_0$。因此 $L$ 只是 $v^*$ 的倍数。既然所有这类向量间的 $H$ 配对为零且 $Hv=0$，只能有 $H=0$。矛盾。

### 极限时的约束

当 $a^{(m)}\to a$，$H_m\to H$ 且各自满足 (3) 时，可对所有指标 $k$ 将
$$
 x\otimes\big(a_k x_k y-(\sum_i a_i x_i y_i)e_k\big)
$$
作为测试向量。这些测试不含除法，随参数连续。如果某个 $a_kx_k\ne0$，直接恢复 (3)。若所有 $a_kx_k=0$，固定 $y$，选满足 $\sum_i a_i z_i y_i=0$ 且有某个 $a_k z_k\ne0$ 的 $z$。当 $y_0=0$ 时取 $z=e_0$，否则取 $z=(-a_1 y_1,a_0 y_0,0)$。将 $x$ 换为 $x+\delta z$ 后让实数 $\delta\to0$ 即可。这也处理了秩六的 $a_2=0$ 情形。

## 3. 假设 PPT 纠缠态任意逼近

如果结论失败，利用同秩投影集合及参数线段的紧性，可以找到 PPT 但不可分的密度矩阵 $X_m$ 收敛到某一 $\rho_t(P)$。这里已经吸收了结论中可能随 $m$ 改变的酉共轭。取迹一分块正见证 $W_m$，使 $\operatorname{tr}(W_m X_m)<0$。

令 $\lambda_m$ 为 $W_m^\Gamma$ 的最大特征值，$\lambda_m\ge1/9$。取单位本征向量 $v_m$。同时选择局部基，使 $v_m$ 的 Schmidt 系数非负递减且仅有 $ii$ 坐标。转置因子在原空间使用共轭基变换。通过取子列，变换后的 $X_m$ 仍收敛到同一谱上的某个 $\rho_t(P)$，投影 $P$ 可重新记名。作分解
$$
  W_m^\Gamma = \lambda_m v_m v_m^* + \eta_m H_m,\qquad
  \|H_m\|_F=1,\quad H_m v_m=0,\quad \eta_m>0.
$$
若余项为零，则由 $X_m^\Gamma\succeq0$ 不可能严格分离。因此可用余项的 Frobenius 范数归一化。$W_m^\Gamma$ 仍分块正，故 $H_m$ 在与 $v_m$ 正交的乘积向量上非负。又有 $\operatorname{tr}(H_m X_m^\Gamma)<0$。

迹一分块正集合紧，见 [PROOF.md](PROOF.md) 第 2 节。再取子列，可令 $W_m,v_m,\lambda_m,H_m$ 同时收敛到 $W,v,\lambda,H$，其中 $\lambda\ge1/9$，$\|H\|_F=1$。记 $A=I+tP$。端点已可分，所以 $\operatorname{tr}(WA)=0$。如 $t<r$，$A$ 为 $I$ 与 $I+rP$ 的严格含 $I$ 凸组合，不可能取零。故 $t=r$。

由 [BOUNDARY.md](BOUNDARY.md) 的全局取等判据，$A^\Gamma$ 有核，且 $W^\Gamma$ 是秩一单位投影。因 $W^\Gamma v=\lambda v$，有 $W^\Gamma=vv^*$，$A^\Gamma v=0$。矩阵 $A$ 正定，因此 $v$ 不可能是乘积向量，前两个 Schmidt 系数严格为正。由上一节，极限 $H$ 满足 (3) 且 $\operatorname{tr}H>0$。

由 [CONTACT.md](CONTACT.md)，存在 $R>0$ 使 $M=A-R(I-W)$ 可分。且 $\operatorname{tr}(WM)=0$。于是 $M^\Gamma$ 的任意有限纯乘积态分解中，所有非零权项都与 $v$ 正交，故 $\operatorname{tr}(H M^\Gamma)\ge0$。利用 $Hv=0$ 得
$$
 0\ \ge\ \operatorname{tr}(H A^\Gamma)
 =\operatorname{tr}(H M^\Gamma)+R\operatorname{tr}H\ >0 .
$$
矛盾，证毕。

## 4. 范围

在临界投影本身，只需 [CONTACT.md](CONTACT.md) 的相切球和唯一性。对其他投影需要全局取等判据来排除取等见证。[INTERVALS.md](INTERVALS.md) 另由正收缩给出有理宽度和显式谱区间。两种方法均未求最大谱邻域，也未覆盖整个 APPT 区域。上面的论证针对有限维的通常拓扑，使用 Frobenius 距离或逐矩阵元最大距离均可。

## 5. 形式化对应

- [NearTests](lean/NearTests.lean) 使用无除法的连续测试恢复约束。[NearTwist](lean/NearTwist.lean)、[NearTrace](lean/NearTrace.lean) 和 [NearZero](lean/NearZero.lean) 证明平均及零迹情形。[NearPolar](lean/NearPolar.lean) 将两个因子同时沿复直线变化，直接取三次 Laurent 系数，七个相位足够。[NearSpan](lean/NearSpan.lean) 接到 `strict_trace`，[NearFace](lean/NearFace.lean) 接到余项的严格配对。
- [NearBad](lean/NearBad.lean) 将反例抽取出的必要条件放宽为闭条件，保留见证、单位余项、Schmidt 系数和本征值。[NearLocal](lean/NearLocal.lean) 证明 PPT 纠缠必可局部变换到这种形式。[NearCompact](lean/NearCompact.lean) 用参数紧性证明这些矩阵组成闭集。这样可以直接在闭集上排除极限，省去手证中的子列选取。
- [NearReject](lean/NearReject.lean) 和 [NearZone](lean/NearZone.lean) 从整段上没有这种极限推出正距离。对原矩阵用 Hermitian 差的平方迹表示 Frobenius 距离平方。单位共轭保持平方迹，故半径同时对所有共轭有效。
- [NearCritical](lean/NearCritical.lean) 的 `near_kernel` 只对单个临界投影附近的密度矩阵断言 PPT 当且仅当可分。它和严格迹引理都只依赖标准三公理。所用局部酉群的紧性另有直接证明。
- [NearSpectrum](lean/NearSpectrum.lean) 的 `spectral_neighbourhood` 给出第 1 节的统一结论，`nearby_values` 给出谱向量的欧氏距离表述。它们通过三个取等分类定理共使用 33 项原生计算判定。见完整依赖表和[重放解释](LEAN.md)。
