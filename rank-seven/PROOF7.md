# 秩 7 端点的证明

## 结论和约定

令 $A=(1+\sqrt2)/2$。对任意复双 qutrit 的分块正算子 $W$ 和任意秩 2 正交投影 $Q$，有
\[
                    \mathrm{tr}(WQ)\le A\,\mathrm{tr}W.                    \tag{7.1}
\]
这里分块正指 Hermitian 且对所有乘积向量期望非负。分离定理给出 $A I_9-Q\in\mathrm{SEP}$，其中 SEP 为不要求归一化的可分正锥。取 $P=I-Q$ 并乘以 $1/(A-1)$，得到 $I+tP$ 在 $t=2+2\sqrt2$ 处可分。与 $I$ 作凸组合覆盖全部更小的非负 $t$。此处对所有投影量化，不要求 $P^\Gamma$ 本身为正。

## 局部行的两个事实

以下按第一因子分成三行，$W_{ij}$ 为 $3\times3$ 块，$d_i=\mathrm{tr} W_{ii}\ge0$。

1. 任意两行上的主压缩 $V$ 作用于 $2\otimes3$，仍然分块正。由 [Horodecki 等的 2×3 判据](https://arxiv.org/abs/quant-ph/9605038) 及锥对偶，$V=X+Y^{\Gamma_B}$，$X,Y\succeq0$。和锥闭，因为和的迹控制两个正项的迹，故收敛序列可逐项抽取收敛子列。只在两行上应用这一结论。
2. 有 $\|W_{ij}\|_*\le\sqrt{d_i d_j}$，其中星号表示迹范数。将上述分解中的两个正项拆成秩一项，每项的非对角块为 $uv^*$ 或其转置，迹范数为 $\|u\|\,\|v\|$。三角不等式后取 Cauchy 即得。特别是某行迹为零时，对应交叉块全零。若 $\mathrm{tr}W=0$ 则 $W=0$，否则以下归一化 $\mathrm{tr}W=1$。

## 等长收缩

写 $Q=UU^*$，$U:\mathbb C^2\to\mathbb C^3\otimes\mathbb C^3$ 为等距映射，两列记为 $u_1,u_2$。存在单位向量 $a$ 使
\[
             U^*(|a\rangle\langle a|\otimes I)U=pI_2,\qquad 0\le p\le1.
\]
事实上，该矩阵对角差、非对角的实部和虚部分别为 $a$ 上三个无迹 Hermitian 二次型（对 $\mathrm{tr}_B u_i u_j^*$ 取相应组合）。三个联合期望值在任一正交基上的平均为零。由 Au-Yeung–Poon 的三厄米矩阵联合数值域凸性定理（见[该定理的另一证明](https://www.sciencedirect.com/science/article/pii/S0024379503006797)），在复维数 3 时这个平均值由一个纯向量取到。

还可只用 $\mathbb{CP}^2$ 的上同调环直接证明这里的特例。对上述三个无迹 Hermitian 矩阵，迹一密度矩阵 $I/3$ 的三个期望都为零。在 Hermitian 矩阵的九维实空间中，取一个不为零的方向使其迹和三个期望都为零。由 $I/3$ 沿此方向走到正锥边界，得到秩至多二的密度矩阵。若秩一，已经完成。若秩二，将三个期望限制在其二维支撑的 Bloch 球上，得到仿射映射到 $\mathbb R^3$，且球内有一个零点。线性部分不满秩时沿核方向可走到球面。满秩时，若无全局纯态零点，则把纯态期望向量除以长度可定义连续映射 $\mathbb{CP}^2\to S^2$。在该二维支撑的 $\mathbb{CP}^1$ 上，它是从包围原点的椭球面向单位球面的径向投影，度数为 $\pm1$。于是 $H^2(S^2;\mathbb Z)$ 的生成元拉回后为 $\mathbb{CP}^2$ 的生成元或其相反数。前者在球面上杯积平方为零，后者在射影平面上平方非零，矛盾。这里用的上同调环与 [Totaro 讲义第 23、24 讲](https://www.math.ucla.edu/~totaro/papers/public_html/fiber.pdf) 中的标准事实相同。

取第 0 行为 $a$，于是
\[
 U=\binom{\sqrt p\,E}{\sqrt{1-p}\,J},\quad
 E^*E=J^*J=I_2,\quad J=\binom{J_1}{J_2},\quad F=JJ^* .
\]
在 $p=0$ 或 $1$ 时任补相应乘零的等距映射即可。令 $F_A=\mathrm{tr}_B F$，在余下两行的适当基下 $F_A=I+\delta Z$，$Z=\mathrm{diag}(1,-1)$，$0\le\delta\le1$，因此
\[
                \|J_1\|_{\rm op}^2\le1,\qquad \|J_2\|_{\rm op}^2\le1-\delta .
\]

置 $x=d_0$，$r=1-x$，$V=W_{\{1,2\}}/r$。若 $r=0$ 则仅第 0 行有贡献，结论显然。否则记 $m=\mathrm{tr}((Z\otimes I)V)\in[-1,1]$，$\gamma=\mathrm{tr}(VF)$。两行的迹分别是 $r(1\pm m)/2$。对 $Q_{i0}=\sqrt{p(1-p)}J_i E^*$ 使用算子范数与迹范数对偶，得到
\[
 \mathrm{tr}(WQ)\le px+(1-p)r\gamma+2\sqrt{p(1-p)xr}\,c,\qquad
 c=\sqrt{(1+m)/2}+\sqrt{(1-\delta)(1-m)/2}.                         \tag{7.2}
\]
没有用到 $W$ 或 $V$ 为 PSD。

## 倾斜估计

对 $0\le h\le1$ 取
\[
 z_*=\min\{\delta,1/[2(1+h)]\},\qquad
 G_h=\max\{1+h\delta,\ \tfrac12+\sqrt{\tfrac14+(1-h)z_*-(1-h^2)z_*^2}\}.
\]
则
\[
                    \gamma\le G_h+h\delta m.                           \tag{7.3}
\]
为证此式，记 $M=F-h\delta Z\otimes I$。显然 $\lambda_{\max}M\le1+h\delta$。下面估计 $\lambda_{\max}M^{\Gamma_B}$。取任一单位测试向量的 Schmidt 展开 $s|0\bar0\rangle+t|1\bar1\rangle$，此处左基随向量选择，右基上横线表示相对于固定偏转置基取共轭。必要时同时互换指标，令 $z=\delta\langle0|Z|0\rangle\ge0$，此时 $z\le\delta$，不要求 $s\ge t$。在不带横线的乘积基，写
\[
 e=F_{00,00},\ f=F_{11,11},\ d=F_{01,01},\ g=F_{10,10},\ w=F_{01,10}.
\]
有 $0\le e,f\le1$，$e+d\le 1+z$，$f+g\le1-z$，$|w|^2\le dg$。期望受矩阵
$\begin{pmatrix}e-hz&w\\\bar w&f+hz\end{pmatrix}$
的最大特征值控制，因两 Schmidt 项右因子正交，倾斜项不贡献非对角元。取 $\lambda=G_h\ge1$，$u=hz$。在 $\lambda I$ 减去此矩阵后，对角非负，行列式至少为
\[
  (\lambda-1+u+(d-z)_+)(\lambda-1+z+g-u)-dg.
\]
该式对 $d\le z$ 递减，对 $d\ge z$ 斜率为 $\lambda-1+z-u\ge0$。代入 $d=z$ 后对 $g$ 仿射。在 $g=0$ 非负，在 $g=1-z$ 等于
\[
  (\lambda-1+u)(\lambda-u)-z(1-z)
  =\lambda(\lambda-1)-(1-h)z+(1-h^2)z^2\ge0 .
\]
末步来自区间 $0\le z\le\delta$ 上抛物线的最大点 $z_*$（$h=1$ 时为常数）。故 $M^{\Gamma_B}\preceq G_h I$。用 $V=X+Y^{\Gamma_B}$ 且 $\mathrm{tr}(X+Y)=1$ 得 (7.3)。取 $h=0$ 得到 $\gamma\le A$。

## 两变量闭域验证

下面给出两变量不等式及其与二阶行列式的关系。其后的闭盒验证可以整段替换成 [HAND7.md 的解析证明](HAND7.md)，后者只用一个多项式展开和四个端点分数。

足以证明
\[
                  c\le A+\sqrt{(A-1)(A-\gamma)} .                     \tag{7.4}
\]
因为 (7.2) 的右端是实对称矩阵
$\begin{pmatrix}p&\sqrt{p(1-p)}c\\\sqrt{p(1-p)}c&(1-p)\gamma\end{pmatrix}$
在单位向量 $(\sqrt x,\sqrt r)$ 上的二次型。令 $v=p/(1-p)$，则 $A I$ 减去该矩阵的行列式乘以 $(1+v)^2$ 后为
\[
 A(A-\gamma)+[A^2+(A-1)(A-\gamma)-c^2]v+A(A-1)v^2,
\]
由 (7.4) 和平方非负得结论。$p=1$ 直接成立。

- 当 $\delta\ge11/20$，Cauchy 给出 $c^2\le2-\delta\le29/20<A^2$。
- 当 $\delta\le1/16$，取 $h=1/2$。由平方根的凹性，(7.3) 给出 $\gamma\le1+w$，其中 $w=\delta(1+m)/2$。写 $B=A-1$，则 $\sqrt{B(B-w)}\ge B-3w/5$，两边平方即可验证。由 $\sqrt{1-y}\le1-y/2$，
  \[
  c^2=1-\delta(1-m)/2+\sqrt{(1-\delta)(1-m^2)}\le2-D,\qquad
  D=\delta(1-m/2)+(1-\delta/2)m^2/2.
  \]
  有 $D\ge(17/20)\delta(1+m)\ge2\sqrt2(3/5)w$。首个不等式在 $\delta>0$ 时由关于 $m$ 的二次式判别式为负得到，$\delta=0$ 时直接成立。所以 $c\le\sqrt2-D/(2\sqrt2)\le\sqrt2-3w/5$，即 (7.4)。
- 其余闭矩形 $[1/16,11/20]\times[-1,1]$ 由 `src/cert7.py` 的有理二分覆盖。每盒对 $c$ 使用最小 $\delta$，并将 $m=\delta/(2-\delta)$ 截入该盒的 $m$ 区间以取最大值。若 $c_{\rm up}\le A_{\rm lo}$ 即通过。否则逐个试 $h=j/40,\ j=0,\ldots,20$。$G_h$ 在 $\delta$ 上非减，$\delta m$ 的上界按 $m_{\rm hi}$ 的符号选 $\delta$ 的端点。以所得 $\gamma_{\rm up}<A_{\rm lo}$ 和向下取整的平方根检查 (7.4)。每次分割共享端点，超深立即报错。首轮 113 叶、最深 11、最小余量至少 $0.000010399160055652$。

## 端点锋利性

取 $r_*=\sqrt2-1$，$\psi=(|00\rangle+r_*|11\rangle)/\sqrt{1+r_*^2}$。分块正见证 $W=(\psi\psi^*)^{\Gamma_B}$ 的两个最高特征向量为 $|00\rangle$ 和 $(|01\rangle+|10\rangle)/\sqrt2$，对应特征值之和 $(1+r_*)/(1+r_*^2)=A$。令 $Q$ 投到这两向量的张成空间，则 $t>1/(A-1)$ 时 $I+t(I-Q)$ 的偏转置在 $\psi$ 上为负。故 (7.1) 给出的全轨道界达到精确 APPT 端点。
