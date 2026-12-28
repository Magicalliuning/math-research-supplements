# 分量分布各层的线性界

本文固定非空有限无向图，各标号边独立以概率一半保留。令 \(K\) 为保留后的分量数，\(F_t=\Pr(K\le t)\)，\(b_t=\Pr(t<K\le t+1)\)。对任意实数 \(t\ge0\) 与正整数 \(T\)，有
\[
 F_t(1-F_t)\le
 \left(\sqrt T+\frac{2^{20}(t+32)}{\sqrt T}\right)b_t .           \tag{1}
\]
令 \(t=s\) 为非负整数，取 \(T=2^{20}(s+32)\)，右侧系数为 \(2048\sqrt{s+32}\)。特别地，若连通概率为 \(c\)，取 \(t=1,T=6144^2\) 得到
\[
          c(1-c)\le11776\,\Pr(K=2).
\]
因而半数图满足
\[
                \boxed{\Pr(K=2)\ge 1/47104.}
\]
这加强了[先前的方差界](ADAPTIVE.md)在各固定层的结论，不需要先假定 \(c\ge1/2\)。上界见 [GLOBAL](GLOBAL.md)。证明完全使用有限和。下面也适用于边决定了一部分的状态。

## 一　稀疏商图的低层概率

沿用 [ADAPTIVE](ADAPTIVE.md) 的状态记号，\(W\) 是已开边，\(R\) 是未决边，\(m=|R|\)，\(k\) 是 \(W\) 的块数，\(L\) 是 \(R\) 中跨当前块的边数。令 \(d_i\) 是块 \(i\) 的未决割边数，故 \(\sum d_i=2L\)。本节的概率均条件于当前状态。

任给 \(r\in\mathbb N\)，有
\[
    ((r+1)k-2L)F_t\le 2^r(t+r)F_{t+r}.                          \tag{2}
\]
对 \(d_i\le r\) 的块，取 \(K\le t\) 的每个补全，令该块的全部未决割边关闭。像的分量数至多 \(t+d_i\)，且块 \(i\) 恰为最终一个分量。每个像至多有 \(2^{d_i}\) 个原像。因此乘 \(2^{-d_i}F_t\) 的计数由相应的保块概率支配。由 \(r+1-d_i\le 2^{r-d_i}\)，每个 \((r+1-d_i)F_t\) 都可用 \(2^r\) 倍的上述概率支付，\(d_i>r\) 时左边非正。一个像保留下来的原块数至多是其分量数，求和得 (2)。

当 \(L\le8k\)，以 \(r=16\) 连用两次 (2)，得到
\[
                 k^2F_t\le [2^{16}(t+32)]^2.                   \tag{3}
\]

## 二　单边影响和

置 \(J={\bf1}_{K\le t}\)。对未决边 \(e\)，揭边的两个条件期望为 \(F_t-g_e,F_t+g_e\)。这里 \(g_e\ge0\)，且 \(g_e\le b_t\)。确实配对只差此边的补全，只有关闭时落在下一层且开边会合并两块才有贡献。环的贡献为零。写 \(I=\sum_e g_e\)。公平位的正负号两两正交，各自与 \(J\) 的内积等于 \(g_e\)，故
\[
  \sum g_e^2\le F_t(1-F_t),\qquad I^2\le L F_t,\qquad I\le L b_t.
\]
令 \(D=2^{19}(t+32)\)。当 \(L\le 8k\) 时，用 (3) 得
\[
          I^2\le Lb_t\sqrt{L F_t}\le D\sqrt L\, b_t.             \tag{4}
\]

所有状态都满足
\[
                     I^2\le D\sqrt{8k}\, b_t.                   \tag{5}
\]
以 \(m\) 归纳。稀疏情形已完成，否则 \(m\ge L>8k\)。在全部 \(2m\) 个单边揭示子状态上等权平均，记为一横。如 [ADAPTIVE](ADAPTIVE.md) 式 (2)，有
\[
 \bar I=(1-1/m)I,\qquad \bar b_t=b_t,\qquad
 \bar k=k-L/(2m)\le (1-4/m)k .
\]
对子状态的归纳假设开方取平均，再用 Cauchy 不等式和平方根的凹性，
\[
 (1-1/m)^2 I^2\le D b_t\,\overline{\sqrt{8k}}
             \le D b_t\sqrt{8k}\,(1-2/m).
\]
这里用的是 \(\sqrt{1-4/m}\le1-2/m\)，遂得 (5)。Lean 使用相同的线性切线形式。结合稀疏情形的 (4) 与稠密时的 \(8k\le m\)，总有
\[
                         I^2\le D\sqrt m\, b_t.                  \tag{6}
\]

## 三　最小影响与方差

每一步按当前状态重选 \(g_e\) 最小的位。由 \(mg_e^2\le1/4\) 和 \(g_e\le b_t\)，以及 \(m g_e\le I\)，其条件方差费用为
\[
 g_e^2\le b_t\min\{1/(2\sqrt m),\,D/m^{3/2}\}.
\]
\(m\le T\) 时第一项至多 \(\sqrt m-\sqrt{m-1}\)。\(m>T\) 时第二项至多 \(2D(1/\sqrt{m-1}-1/\sqrt m)\)。逐步使用母状态方差等于两子状态方差的平均加 \(g_e^2\)，且两子状态的 \(b_t\) 平均正好为母状态的 \(b_t\)，望远镜求和得 (1)。故常数只和阈值有关。

## 核验范围

[LayerEdits](../lean/LayerEdits.lean) 证明 (2)、(3)。[LayerBessel](../lean/LayerBessel.lean) 以逐位方差分解证明一次项平方和估计。[LayerCost](../lean/LayerCost.lean)、[LayerInfluence](../lean/LayerInfluence.lean) 证明 (4) 至 (6)。[LayerTail](../lean/LayerTail.lean)、[LayerLinear](../lean/LayerLinear.lean) 的 layer_linear、reliability_linear、half_linear 完成求和与原题计数衔接。形式化使用原题的有限简单图，允许固定开边和任意自由边集。标号重边的扩展用本文计数证明。
