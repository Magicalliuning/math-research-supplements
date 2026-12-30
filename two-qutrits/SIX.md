# 秩六的纯 Lean 证明和外幂伴文修正

**可直接引用的本地定理。** lean/Six.lean 中的 Wave.direct6 证明任意 $9\times9$ 复 Hermitian 幂等矩阵 $P$ 若秩为六，则 $I+2P$ 可分。Wave.sep_iff6 和 Wave.appt_asep6 对所有 $t\ge0$ 给出可分阈值及 APPT 等价。可分谓词 Zeta2.Sep 用半正定乘积、加法、非负实倍数归纳定义。秩六这条证明不依赖前文数值部分、Python 执行结果或外部判定公理。

## 1. 伴文中需要修正的推导

来源为 Shiyun Peng 的[秩三减项外幂预印本](https://isitsolved.com/journal/2612.01699/exterior-cubes-and-absolute-separability-for-rank-three)，本说明针对 [Zenodo 25440494](https://doi.org/10.5281/zenodo.25440494) 的 papers/rank-three/main.tex，具体是式 (5)、(7) 之后的 $T$ 下界。本地数据包固定了版本。下文沿用其中的块记号。

令 $\widehat K=I_2\otimes(K_{00}+K_{11})$，$K'=\widehat K-K$。$K'$ 与第一因子偏转置酉等价。给定对称三阶张量 $h$ 和两块无迹三阶矩阵 $Z_0,Z_1$，令

$$
L_{ij}=Z_i Z_j^*,\quad R_{ij}=Z_j^*Z_i,\quad N_{ij}=\operatorname{tr}(Z_i Z_j^*)I_3,\quad
G_{ij}=\sum_{kl}h_{ikl}\bar h_{jkl}I_3 ,
$$
$$
H_{ij}=\sum_{kl}h_{ikl}\varepsilon_{2jl} Z_k^*,\quad M=H+H^*,\quad
T=23L-13\widehat L+37R+10\widehat R+36N'-46G+58\widehat G-40M .
$$

以下在任意 $z=(z_0,z_1)$ 上求二次型。记 $B_+=(\widehat R+R)/2$，$D=\widehat L-L/2$。原档中的分拆以 $13N'\ge13(\widehat L-L)$ 以及 $23N'\ge23R'/2$ 估计。但

$$37R+10\widehat R=47 B_+-27R'/2.$$

因此该分拆只能留下 $-2R'$，无法直接得到文中的 $+3R'/2$。这是证明步骤的缺口，不意味着结论为假。下面直接补上更强的估计。

## 2. 用两个显式平方和补足

令 $V_{abc}=(Z_0)_{ab}(z_1)_c-(Z_1)_{ab}(z_0)_c$。由于 $Z_i$ 无迹，有 $\sum_a V_{aac}=0$。令 $J$ 交换第一个与第三个指标，$v_a=\sum_b V_{abb}$，$U_{abc}=v_a[b=c]$。写 $E=\|V\|^2=N'$，$S=\operatorname{Re}\langle V,JV\rangle=\widehat L-L$，$b=\|v\|^2=R'$。则
$\|U\|^2=3b$，$\langle U,JU\rangle=b$，$\langle V,U\rangle=b$，$\langle JV,U\rangle=0$。
两个平方的非负性给出

$$
\begin{aligned}
\|2(V-JV)-(U-JU)\|^2 &=8(E-S)-4b\ge0,\\
\|4(V+JV)-(U+JU)\|^2 &=32(E+S)-8b\ge0 .
\end{aligned}
$$

故 $36E-13S=49(E-S)/2+23(E+S)/2\ge121b/8$。于是

$$
T\ge 10L+47B_++13R'/8+12G+58G'-40M\ge0.
$$

最后一步由 $|M|\le2\sqrt{G'B_+}$ 和 $47\cdot58>40^2$。对 $T'$ 用 $L\le2(N-R)$，得
$T'\ge10D+46B_++24R'+58G+12G'+40M\ge0$。将交叉项各半分给 $|M|\le2\sqrt{GD}$ 和 $|M|\le2\sqrt{G'B_+}$ 即可。lean/WTrace.lean 的 trace_minus、trace_plus、trace_combined 验算平方和，WForms.lean、Mix.lean 和 Plane.lean 将其连接至实际块二次型。这些证明包含退化情形，无需除以 $b$ 或对 $Z_i$ 加可逆假设。

再加入 $3I_2\otimes\sum_iY_i^*Y_i$ 仍然 PPT。由已形式化的 $2\times3$ 充分性，局部块可分。这一步在 Wave.Cube.sep_patch 使用本地 BaseZ2.lean 的定理，后者从上一轮的 standalone/ZetaPublication.lean 原样复制。

## 3. 有限正组合取代连续平均

用三个正交列向量作为 $Q=I-P$ 的基，形成未除以 $\sqrt6$ 的全交错三阶张量 $T_0$。把它沿一侧切片，拆成 10 个对称标量槽位和 8 个无迹矩阵槽位。具体定义见 lean/Alternating.lean 和 Encode.lean。以一个方向为法向，取两个长度相等且正交的整数平面向量，用它们收缩这 18 个槽位得到上节的 $h,Z,Y$，把可分局部块经局部线性映射送回 $3\times3$。再对五次单位根作有限相位平均。每一项保持可分性，次数差不超过四，故平均恰好筛去非零特征标。

本轮采用以下整数方向及其不同排列。权重已经吸收平面取整后的尺度，统一分母为 $122308704000$。

| 方向 | 排列数 | 每项整数权重 |
|---|---|---|
| $(0,0,1)$ | 3 | 2279089715 |
| $(0,3,4)/5$ | 6 | 11680 |
| $(2,3,6)/7$ | 6 | 94 |
| $(4,4,7)/9$ | 3 | 657 |

src/design.py 构造这些数据并单独做整数核对。Lean 直接审查 Design.lean 的整数表在局部变换下的有效性，不需要信任选择方向的程序。Kern.lean 区分 $AB^*$、$B^*A$ 和 $\operatorname{tr}(AB^*)I$ 三种双线性型。Seed.lean、Phase.lean、Design.lean 保证表对应的算子可分。Target.lean 给出目标表。Identify.lean 用 decide +kernel 对 $9\cdot18^2=2916$ 个槽位逐一证明

$$4\cdot {\rm cutTable}=122308704000\cdot {\rm goalK}.$$

其中 252 个槽位通过相位选择。无需假定该设计对任意其他被积函数也精确。

## 4. 回到投影

EvalTarget.lean、Cancel.lean 验证互换局部因子后，目标表的附加项两两抵消。Red.lean 证明两侧反对称切片的单粒子矩阵之和为
$2\sum_{a,b}T_0(i,a,b)\overline{T_0(j,a,b)}$。Frame.lean、Exterior.lean 对正交标架展开得此矩阵恰为 $4Q$。Glue.lean 的 ext_recover 因而把两个可分算子之和还原为

$$
4\operatorname{tr}(4Q) I-8(4Q)=16(3I-2Q).
$$

除以 16 后用 $Q=I-P$，得到所需 $I+2P$。对 $0\le t\le2$ 由凸组合推出。越界 NPT 见 PROOF.md 的第 1 节。Six.lean 的四个主结果只依赖 propext、Classical.choice 和 Quot.sound。
