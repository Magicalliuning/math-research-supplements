# 三个可直接使用的谱区间

## 1. 判据

令 $\rho$ 为双 qutrit 密度矩阵。如果它的九个特征值**全部落在下表同一行**的闭区间内，则
$$
\forall U\in U(9),\quad
  (U\rho U^*)^\Gamma\succeq 0\quad\Longleftrightarrow\quad U\rho U^*\ \text{可分}.
$$
特别地，$\rho$ 绝对 PPT 当且仅当它绝对可分。这里没有特征值重数假设。行号 $p$ 只标明和哪条射线对应。不能从区间条件单独推出 $\rho$ 是 PPT。

| 对应行 $p$ | $k=9-p$ | $\ell$ | 统一下限 $l$ | 统一上限 $u$ | $s_p$ | 保证宽度 $b_p$ |
|---|---:|---:|---:|---:|---:|---:|
| 4 | 5 | $178077/100000$ | $78077/1102693$ | $178077/1102693$ | $100000/78077$ | $21/10^8$ |
| 5 | 4 | $317/200$ | $117/2053$ | $317/2053$ | $200/117$ | $16/10^7$ |
| 6 | 3 | $149999/100000$ | $49999/1049991$ | $149999/1049991$ | $100000/49999$ | $27/10^8$ |

这里 $D=9\ell-k$，$l=(\ell-1)/D$，$u=\ell/D$，$s_p=1/(\ell-1)$。精确的 $l,u,s_p$ 连同余量见 intervals.tsv。三条射线上的绝对 PPT 端点仍是 bounds.tsv 中的 $r_p$。

**两个推论。**

1. 对整个闭线段 $0\le t\le r_p$，任意秩 $p$ 正交投影 $P$ 和距 $\rho_t(P)=(I+tP)/(9+pt)$ 不超过 $b_p$ 的密度矩阵，上述判据都成立。状态的距离可取 Frobenius 范数，谱的距离可取欧氏范数。三行可共用 $21/10^8$。这些是保证值，未求最大宽度。
2. 对**单个**秩 $p$ 投影 $P$，只要 $0\le t\le s_p$ 就有
$$
 I+tP\ \text{可分}\quad\Longleftrightarrow\quad 1+t\lambda_{\min}(P^\Gamma)\ge0 .
$$
三行都有 $s_p>r_p$。若 $\lambda_{\min}(P^\Gamma)\le1-\ell$，上式甚至对所有 $t\ge0$ 成立，因为右边为真已经推出 $t\le s_p$。因此对这类投影，单独的可分阈值恰为 $-1/\lambda_{\min}(P^\Gamma)$。区间 $(r_p,s_p]$ 中存在 NPT 的共轭，绝对可分下界没有越过 APPT 端点。

## 2. 从投影改为正收缩

Shiyun Peng 的[原稿](https://doi.org/10.5281/zenodo.25440494)第 16–18 页已有定性邻域结论。NEIGHBORHOOD.md 将其中的极限论证形式化。以下给出另一条定量路线，使用相同的整数乘子和网格。记号及通用引理见 PROOF.md。

九个谱值在 $[l,u]$ 中恰好表示
$$
 D\rho=\ell I-R,\quad 0\preceq R\preceq I,\quad \operatorname{tr}R=k.
$$
同样的表示对所有共轭成立。固定这样一个 $R$，假设 $X=\ell I-R$ 是 PPT 却不可分。由严格分离和紧性，取使 $a=\operatorname{tr}(WR)$ 最大的迹一分块正 $W$。必有 $a>\ell$。

### 定态条件用原来的 $R$

对任意 Hermitian $J$，令 $F=J\otimes I$。$W_\varepsilon=(I+\varepsilon F)W(I+\varepsilon F)$ 分块正，故
$a\operatorname{tr} W_\varepsilon-\operatorname{tr}(W_\varepsilon R)\ge0$。迹零分块正算子为零，故这个式子也覆盖迹为零的扰动。常数项为零，线性项只能为零。取单位向量 $x$ 和 $J=xx^*$，写 $w_x(Y)=\operatorname{Re}\operatorname{tr}(FY)$，得
$$
 w_x(WR)=a w_x(W).
$$
这里取实部即可，不要求 $WR=RW$。$B=2R-I$ 满足 $BB^*\preceq I$，因为
$$
 I-BB^*=4(R-R^2)=4\big((I-R)R(I-R)+R(I-R)R\big)\succeq0 .
$$
由 Cauchy 不等式
$$
 (2a-1)^2 w_x(W)^2=w_x(WB)^2\le3w_x(WBB^*W)\le3w_x(W^2).
$$
交换两个因子同理。于是 PROOF.md 第 3 节的四阶迹下界仍成立，取同一 $c$。这是在固定 $R$ 上最大化的结果。

### 谱和角帽用第一个投影 $Q$

令 $Q$ 为 $W$ 最大 $k$ 个本征方向的投影。对任意 Hermitian 矩阵 $H$，将 $R$ 写在 $H$ 的降序本征基下，对角元在 $[0,1]$，和为 $k$。所以 $\operatorname{tr}(HR)$ 不超过 $H$ 的前 $k$ 个特征值之和。代入 $H=W$ 有
$$
 WQ=QW,\qquad \operatorname{tr}(WQ)\ge a>\ell .
$$
用这个前 $k$ 项和作四次矩上界并将 $W^\Gamma$ 的顶向量做 Schmidt 标准化。局部换基时同时变换 $R$ 和 $Q$，$X$ 的 PPT 性保持。对角帽分支，证书所需的是 $W,Q$ 对易、$Q^2=Q$、迹、分块正性、谱范围与相应纯度界，现已满足。不需要 $W$ 对 $Q$ 再次最优。

前两行的矩估计和分段沿用主证。秩六这次须连同谱引理一起把门槛降低。取
$$
 m=149999/300000,\quad n=-49999/400000,\quad
 a_3=408249/10^6,\quad b=1/2,\quad c=1,\quad T_0=3m^2+4n^2.
$$
沿用四阶迹推导，得到 $\lambda=\lambda_{\max}(W^\Gamma)>81/100$，且 $T=\operatorname{tr}(W^2)\ge451/500$ 时 $\lambda>413/500$。后者仍将次大特征值按 $53/100$ 切分。可令 $d=T-T_0$，在 $T\in[451/500,1]$ 使用
$$
 d\sqrt d\le(217/500)d-(2/25)(1-T).
$$
这是因为 $d\ge2/25$，且 $1-T_0\le(217/500)^2$ 直接给出 $\sqrt d\le 217/500-(1-T)$。代入两个分支，需证的下界减上界是凹二次式，端点均严格为正。独立的有理核验还将含一个根号的不等式在正项断号后直接平方比较。降低目标后的 22,198 个 Gram 块已由两套后端复核。

### 内区外推后重新选投影 $Q'$

设 $v$ 是 $W^\Gamma$ 的单位顶向量，$H=(vv^*)^\Gamma$。由 **$X$ 自身 PPT**，$\operatorname{tr}(HR)\le\ell$。若 $\lambda=1$，平方迹界推出 $W=H$，矛盾。故 $\lambda<1$。

在最后一段的内区，写
$$
 Y=H+\frac{1-\lambda_*}{1-\lambda}(W-H)
$$
其中 $\lambda_*$ 对应三行依次为 $94/100,92/100,90/100$。系数至少为一，于是 $\operatorname{tr}(YR)\ge\operatorname{tr}(WR)>\ell$。现在取 **$Y$** 的前 $k$ 个本征方向投影 $Q'$，得 $\operatorname{tr}(YQ')>\ell$。不需要 $Q'=Q$。

$Y$ 是迹一 Hermitian 矩阵，$Y^\Gamma v=\lambda_*v$。在使 $H$ 期望为零的乘积向量上，$Y$ 的期望为非负倍的 $W$ 期望。于是 $(Y,Q')$ 符合内区证书的全部条件，矛盾。这一分支不要求 $Y$ 整体分块正。两个分支覆盖全部情形，区间判据成立。

## 3. 宽度如何得到

低谱值 $1/(9+pt)$ 随 $t$ 下降，高谱值 $(1+t)/(9+pt)$ 随 $t$ 上升。因此仅须计算端点的两个余量
$$
 \frac1{9+pr_p}-l=\frac{p[1-r_p(\ell-1)]}{(9+pr_p)D},
 \qquad
 u-\frac{1+r_p}{9+pr_p}=\frac{k[1-r_p(\ell-1)]}{(9+pr_p)D}.
$$
用 $r_p$ 的有理上包围逐行验证二者都至少为 $b_p$。Hermitian 差的算子范数不超过 Frobenius 范数，所以球中谱值仍在区间内。谱坐标中把两个谱放在同一基下即可。

## 4. 在绝对端点还能加入多少偏转置扰动

上面的谱区间给出另一个直接作用于三条射线的定量结论。令
$$
 c_p(t)=\frac{1-t(\ell-1)}3 .
$$
设 $A=I+tP$ 满足 PPT，$0\le t\le s_p$，$Y$ 为**任意**九阶密度矩阵。则
$$
 \boxed{\quad A+sY^\Gamma\ \text{可分}\qquad(0\le s\le c_p(t)).\quad}
$$
特别地，$t=r_p$ 时 $c_p(r_p)>0$，对全体同秩 $P$ 同时成立，包含有核的临界投影。$Y$ 自身可以纠缠，$Y^\Gamma$ 可以有负特征值。这里的系数针对未归一化的 $I+tP$，没有主张最大值。

证明如下。$\|Y^\Gamma\|_{\rm op}\le\|Y^\Gamma\|_F=\|Y\|_F\le1$，因此新矩阵谱落在 $[1-s,1+t+s]$，迹为 $N=9+pt+s$。记 $a=1-t(\ell-1)$。对第 1 节表中的常数，逐行有 $D+\ell-1<3p$、$D-\ell<3k$。由 $s\le a/3$ 得
$$
 D(1-s-Nl)=pa-(D+\ell-1)s\ge0,\qquad
 D(Nu-1-t-s)=ka-(D-\ell)s\ge0 .
$$
归一化后恰在第 1 节的谱区间内，又有 $A^\Gamma+sY\succeq0$，结论成立。

对偶形式也有用。对任意迹一分块正 $W$，记 $b=\operatorname{tr}(WA)$。将 $Y$ 遍历所有纯态，立即得到
$$
 bI+c_p(t)W^\Gamma\succeq0,\qquad
 b\ge c_p(t)\max\{0,-\lambda_{\min}(W^\Gamma)\}.
$$
由此在三个绝对端点给出同秩所有投影共同的严格排除量。若见证的偏转置有负谱，它在端点就有正余量。取等见证必须是某个正半定算子的偏转置。这一估计控制的是任意 $W$ 的负谱，与最大相切球 只在已知临界投影处控制 $W$ 到唯一支撑见证的距离互补。

## 5. 复核入口

- intervals.py 与 整数日志 核对三行的分段、正余量、谱端点和保证宽度。主证的全量正定性核验由 replay-integer-final.log 提供。
- BoxEffect 至 BoxPeaks 证明收缩、驻点、四阶迹和重排。BoxSix、BoxSixLevels 证明降低目标的秩六谱估计。BoxRotation、BoxTest 和 BoxRule 将两次选投影接到有限条件。
- BoxExplicit 给出三行谱区间、固定投影判据及显式邻域。公理清单和重放范围见 LEAN.md。
- GapAdd 处理未归一化谱区间、通用偏转置扰动。GapWitness 给出任意投影端点的统一扰动、对偶矩阵估计和取等见证偏转置的正性。具体系数包围区间见表中 `buffer_lo` 和 `buffer_hi`。
