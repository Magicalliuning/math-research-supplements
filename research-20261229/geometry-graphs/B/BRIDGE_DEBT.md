# 用桥的期望和两分量割的宽度控制连通概率

设 \(G\) 是任意非空有限无向图。允许带标号重边，环删除。独立地以概率一半开放每条边，记 \(K\) 为分量数，置
\[
    c=\Pr(K=1),\qquad b=\Pr(K=2),\qquad k=|V|,\quad L=|E|.
\]
对每个恰两块的状态，令 \(w\) 为原图在两块之间的边数。令 \(I=\mathbb E[{\bf1}_{K=2}\, w]\)。它也等于
\(\mathbb E[{\bf1}_{K=1}\cdot\#\{\text{开放子图中的桥}\}]\)。给任一跨块边翻成开，即在两类带指定边的状态间给出双射。

**定理。** 有
\[
                 c(1-c)+\frac{2I^2}{5k}\ \le\ 24 b .              \tag{1}
\]
特别地，任意半数简单图满足
\[
        \Pr(K=2)\ \ge\ \frac1{96}+\frac{I^2}{60k}
                  \ \ge\ \frac1{96}+\frac1{240k}.
\]
最后一步用下文 (6) 在 \(c=1/2\) 时给出的 \(I\ge1/2\)。
这加强了[一般分量层估计](LAYERS.md)在第一层给出的 \(1/47104\)。证明的关键是把桥数的二次项一起归纳。它在边数较多时支付揭示单边引起的方差损失。在边数较少时，用删去一个顶点后的分量和割的编码长度直接估计。本文只处理第一层，不改变其他层的结论。

## 一　单边递推与稠密情形

对一条边 \(e\)，记 \(g_e\) 为恰两块且 \(e\) 跨块的概率。它等于强制打开该边时连通概率的增加量，也等于强制关闭时的减少量。这由成对状态只差一个位得到。故
\[
          I=\sum_e g_e,\quad 0\le g_e\le b,\qquad
          I^2\le L\sum_e g_e^2\le L c(1-c).                        \tag{2}
\]
最后一步把连通示性函数投影到各边的独立正负号，使用 Bessel 不等式。揭开 \(e\) 后，开时收缩该边，关时删除它。令横线表示这两种结果的平均，则
\[
       \bar b=b,\quad \overline{c'(1-c')}=c(1-c)-g_e^2,\qquad
       \bar I'=I-g_e,\qquad\bar k'=k-1/2.                           \tag{3}
\]
第三式成立是因为每条其余边的连通概率增量在两子状态中取平均等于原增量。收缩产生的环贡献为零。

按 \(L\) 归纳。无边及 \(k=1\) 显然。当 \(L\ge5k\) 时，取 \(g=g_e\le I/L\)，对两个子状态应用 (1)。Cauchy 不等式和 (3) 给出左端平均至少
\[
          c(1-c)-g^2+\frac{2(I-g)^2}{5(k-1/2)}.
\]
这不低于 (1) 的左端，因为
\[
   (I-g)^2-(k-1/2)\left(I^2/k+5g^2/2\right)
       =\frac{(I-5kg)^2}{2k}+3g(I-5kg)+\frac94g^2\ \ge0 .
\]
下面只需处理 \(L<5k,\ k\ge2\)。若 \(c=0\)，由 (2) 立即成立。其余情形 \(0<c<1,\ b>0\)，后一项可从一棵生成树去一条边得到。

## 二　小图与两项熵估计

先有任意 \(L\) 下的粗界
\[
                         c(1-c)\le \sqrt L\, b .                 \tag{4}
\]
仍揭示最小增量的边。由 (2)，\(g\le1/(2\sqrt L)\le\sqrt L-\sqrt{L-1}\)。故 \(g^2\le(\sqrt L-\sqrt{L-1})b\)。对子状态归纳即得 (4)。

对无序非空两分划 \(S\) 记跨边数 \(w_S\)，分量恰为这两块的概率 \(b_S\)。所有跨边必须关闭，所以
\[
             \sum_S 2^{w_S} b_S\le 2^k.
\]
采用松的 \(2^k\) 以避免选代表。对整数 \(v\)，有 \(v\le 2^{v-1}\)。令 \(v=w_S-k-4\) 后求和，得
\[
             I\le(k+4)b+1/32,\qquad
     \frac{2I^2}{5kb}\le \frac25(1+4/k)I+\frac1{16}.             \tag{5}
\]
第二步用 \(I/b\le L<5k\)。

另有
\[
                            c\log_2(1/c)\le I .                    \tag{6}
\]
这是立方体的边界不等式。直接按边数归纳，在一位的两个分支上有 \(x\le y\)，平均为 \(c\)，该位的增量为 \((y-x)/2\)。函数 \(F(t)=t\log_2(1/t)\) 取 \(F(0)=0\)。需证 \(2F(c)-F(x)-F(y)\le y-x\)。固定 \(x+y\)，左侧关于 \(y-x\) 凸，在 \(0\) 和 \(x+y\) 处分别等于 \(0\) 和 \(x+y\)。故它在两端连线之下。用 (3) 完成归纳。

## 三　删点的桥数代价

这里 \(k\ge3\)。令 \(B_v\) 为恰两块且一块为单点 \(v\) 的概率，\(d_v\) 为原度数。令 \(I_v\) 计连通态中与 \(v\) 邻接的桥的数量期望，仍把所有非连通态按零计算。则
\[
        \frac{2}{15}(12-d_v)c
             \ \le\ I_v+264\,{\bf1}_{d_v\le11}B_v .              \tag{7}
\]
证明时，固定所有不碰 \(v\) 的边的状态。去掉 \(v\) 后有 \(q\ge1\) 个分量。若到某块无备选边，就没有连通补全。否则记到各块的备选边数为 \(s_i\ge1,\ \sum s_i=d_v\)。在连通补全中这 \(q\) 组分别在非空子集上均匀。到某一块的桥恰在该组只开一条时出现，对 \(I_v\) 的条件均值贡献是 \(s_i/(2^{s_i}-1)\)。

对每个整数 \(s\ge1\)，有 \(s/(2^s-1)\ge(2/15)(6-s)\)，检查 \(s=1,\ldots,5\) 即可。因此 \(q\ge2\) 时仅用 \(I_v\) 就足够。若 \(q=1\)，有 \(2^{d_v}-1\) 个连通补全，一个单点分离补全，所有连通补全的桥数贡献合计 \(d_v\)。对 \(1\le d\le11\)，
\[
              \frac{2}{15}(12-d)(2^d-1)-d\le264,
\]
逐项整数核查即可。更高的度数使 (7) 左侧非正。解除条件即得 (7)。

将 (7) 对所有顶点相加。每条桥被计两次。不同的单点分离事件互斥。由于 \(L<5k\)，令
\[
    Z=I+132\sum_{v:d_v\le11} B_v,\qquad
    w_S^*=w_S+132\,{\bf1}_{S\text{ 有度数至多 11 的单点块}},
\]
便有
\[
     \tfrac{2k}{15}c\le Z=\sum_S w_S^*b_S,\qquad
     \sum_S 2^{w_S^*}b_S\le2^k+k\,2^{132}
                           \le 2^{\ell},\quad \ell=\max(k+1,144).    \tag{8}
\]
最后一步当 \(k\le143\) 用 \(k\le 2^{11}\)，当 \(k\ge144\) 用 \(k\le 2^{k-132}\)。

以 \(b_S/b\) 为权，用 Jensen 不等式得
\(Z/b\le\ell+\log_2(1/b)\)。令 \(Q=c/b\)。当 \(Q\ge4\)，由 (6) 有
\[
         Z/b \le \ell+\log_2 Q+Z/(Qb).
\]
代入 (8)，用 \(\log_2 Q\le Q/2\)（从 4 起由导数或凸性得到），可得
\[
                  Q\le \frac{k+(15/2)\ell}{k-15/4}
                  \qquad(k\ge4,\ Q\ge4).                         \tag{9}
\]
特别地，\(71\le k<144\) 有 \(Q\le35/2\)，\(k\ge144\) 有 \(Q\le9\)。这两项对 \(Q<4\) 也成立。

## 四　大阶稀疏状态的连通概率

对固定根 \(o\)，有
\[
           c\le\prod_{v\ne o}(1-2^{-d_v}),\qquad
           k\le11+1024\ln(1/c).                                  \tag{10}
\]
第一式也可见[原始乘积界](https://github.com/Magicalliuning/half-connected-spanning-subgraphs-lean/blob/be4c25d12845574549aea962890ebb68bef687a0/docs/FULL_PRODUCT.md)。这里给简短的删缩证明。若根没有邻边，结论显然。否则揭一条根到 \(v\) 的边，开时收缩到根，关时 \(d_v\) 少一。其余非根点度数在两种结果下都不变。收缩时的平行边保留标号。归纳后平均，\(v\) 提供的因子是 \((1+(1-2^{-(d_v-1)}))/2=1-2^{-d_v}\)。第二式用 \(-\ln(1-z)\ge z\)，以及对整数 \(d\ge0\) 成立的 \(11-d\le 2^{10-d}\)，再用 \(\sum d_v=2L\le10k\)。

由 (2) 和 (10)，
\[
 I^2\le5\left(\frac{11}4+1024\,c(1-c)\ln(1/c)\right)<37^2.             \tag{11}
\]
确实，\(\ln 4\le7/5\) 由 \(4\le(61/60)^{84}\) 及 \(\ln(1+t)\le t\) 得出。对 \(1/(4c)\) 用同一条对数切线，得到
\[
  c\ln(1/c)\le 1/4+2c/5,\qquad
  (1-c)(1/4+2c/5)=169/640-(16c-3)^2/640.
\]
故在稀疏情形有统一的 \(I\le37\)。

## 五　常数收口

把 (5) 加到第一项 \(c(1-c)/b\) 上。

* \(2\le k\le70\) 时，(4) 给第一项至多 \(\sqrt{350}<75/4\)。又 \(I\le\sqrt{5k}/2\)，所以 \((1+4/k)I\le75/8+13/4\)。
* \(71\le k<144\) 时，(9) 给第一项至多 \(35/2\)，且 \(I\le14,\ 1+4/k\le15/14\)。
* \(144\le k<800\) 时，第一项至多 9，且 \(I\le32,\ 1+4/k\le33/32\)。
* \(k\ge800\) 时，第一项至多 9，\(1+4/k\le201/200\)，\(I\le37\)。

各行代入的和均小于 24。(1) 得证。该不等式给出半数等式对两分量层的新限制，本身不推出无穷性。


## 六　Lean 4.33.1 对应范围

本组文件在命名空间 `CutFlower.Ledger` 下，固定原简单图的顶点集，以开放边集 \(W\) 的分量作为当前点，以可选边集 \(R\) 的原始边标签计重数。收缩后环允许留在 \(R\)，它们的增量为零，\(L\) 仍计入它们，度和至多 \(2L\)。一般抽象重图的表达在手证中给出。形式化所处理的全部状态已经对所需删边和缩边封闭。

* [LedgerStep](../lean/LedgerStep.lean) 证明平方项递推，[LedgerProof](../lean/LedgerProof.lean) 的 `bridge_bound` 合并所有状态。未用连通性假设。桥的两种解释分别见 [LedgerOpened](../lean/LedgerOpened.lean) 和 [LedgerWidth](../lean/LedgerWidth.lean)。
* [LedgerEntropy](../lean/LedgerEntropy.lean) 逐位证明 (6)。[LedgerRoot](../lean/LedgerRoot.lean)、[LedgerRootLog](../lean/LedgerRootLog.lean)、[LedgerTangent](../lean/LedgerTangent.lean) 给出 (10)、(11)。
* (7) 用了更短的证明。固定 \(v\) 以外各边后，若有至少两个其余分量，将其中一个和剩余各块分成两组，分别形成大小为 \(s,d-s\) 的活动割。对大小为 \(s\) 的活动割中每一条边 \(e\)，[LedgerLocal](../lean/LedgerLocal.lean) 从带标记的割边修补单射得 \(c\le(2^s-1)g_e\)。于是单组总贡献仍至少为 \(2(6-s)c/15\)，两组之和足够。仅有一个其余分量时，不开任何边给单点分离项。详见 [LedgerRates](../lean/LedgerRates.lean)、[LedgerTwoCuts](../lean/LedgerTwoCuts.lean)、[LedgerStar](../lean/LedgerStar.lean) 与 [LedgerDouble](../lean/LedgerDouble.lean)。
* [LedgerCodes](../lean/LedgerCodes.lean) 为所有可能标签编码。[LedgerThird](../lean/LedgerThird.lean) 证明低度奖励最多一次。[LedgerExtra](../lean/LedgerExtra.lean)、[LedgerPowers](../lean/LedgerPowers.lean)、[LedgerJensen](../lean/LedgerJensen.lean)、[LedgerRatio](../lean/LedgerRatio.lean) 给出 (8)、(9)，[LedgerRaw](../lean/LedgerRaw.lean)、[LedgerClose](../lean/LedgerClose.lean)、[LedgerSparse](../lean/LedgerSparse.lean) 完成稀疏情况。
* [LedgerGraph](../lean/LedgerGraph.lean) 的 `graph_bound`、`half_bridge`、`half_enhanced`、`half_lower` 直接使用原题的简单图、连通生成子图数、半数判词和恰两块的子图集，最后一条是不含实数的严格不等式 \(2^m<96\#\{K=2\}\)。

