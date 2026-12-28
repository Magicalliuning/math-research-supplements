# 自适应揭边与不含顶点数的分量估计

设 \(G\) 为非空有限无向图，允许标号重边。各边独立公平保留，\(K\) 为分量数，\(M=\mathbb EK\)，\(c=\Pr(K=1)\)。以下结论不限于某一阶的图。全篇对数均为自然对数。

**结论。**

* \(c\ge1/2\) 时有 \(\mathbb E K^2<2^{68}\)。若 \(c=1/2\)，则 \(\Pr(K=2)>2^{-271}\)。这两个常数选得很宽，以便只用有限代数不等式做核验。后文有更强的版本。
* 对任意 \(c\)，每个固定 \(q>1\) 都有只依赖 \(q\) 的有限常数 \(C_q\)，满足
  \[
                  \log \mathbb E q^K\le C_q M.                    \tag{1}
  \]
  因而对所有可靠度至少一半的图，分量数有一致有界的每一固定指数矩。
* 特别地，所有失效割的期望个数 \(\mathbb E(2^{K-1}-1)\) 在 \(c\ge1/2\) 时一致有界。给定 \(s\)，每个小于等于 \(r\) 的跨边数所对应的 \(s\) 块无序划分合计至多 \(O_s(2^r)\)。这些界既不需要最小割假设，也不含图的阶数。

[前一轮分量估计](https://github.com/Magicalliuning/half-connected-spanning-subgraphs-lean/blob/be4c25d12845574549aea962890ebb68bef687a0/docs/LOG_COMPONENTS.md)在一阶矩上为 \(O(\log n)\)。这里不依赖那一估计。下面先证明有限代数版本，再给出任意指数矩的证明。失效概率与失效割期望的区别是网络可靠度估计中的基本问题，可参见 [Karger 的 STOC 2020 论文](https://people.csail.mit.edu/karger/Papers/lastrel-stoc.pdf)。这里没有使用该文的估计，也不对其算法或优先权作结论。

## 1　任意部分赋值上的影响

已经开启的边集合记为 \(W\)，未决定的边集合为 \(R\)，\(m=|R|\)。其余边视为关闭。记 \(k\) 为只保留 \(W\) 时的分量数。在这些块上，\(R\) 中有 \(L\) 条非环边，度数为 \(d_1,\ldots,d_k\)。环不计入度数，但可以占用自由位。以下 \(U\) 为该局部状态中公平补全的分量数均值，\(1\le U\le k\le m+U\)。

揭示位 \(e\in R\) 时，令关闭及开启后均值分别为 \(U+g_e,U-g_e\)，因而 \(0\le g_e\le1/2\)。事实上 \(2g_e\) 等于在其余自由位补全后，\(e\) 两端仍不同块的概率。记 \(I=\sum_{e\in R}g_e\)。若揭示位后两种状态的影响和为 \(I_e^-,I_e^+\)，则
\[
        I_e^-+I_e^+=2(I-g_e),\qquad
        \sum_{e\in R}(I_e^-+I_e^+)=2(m-1)I .                    \tag{2}
\]
逐个未揭示位的均值差作平均即可。设 \(a_e\in\{0,1\}\) 表示该边在当前块之间，\(2g_e\le a_e\)。用 (2) 的第一式对 \(m\) 归纳，\(I\le k-U\)，因为子状态的块数平均是 \(k-a_e/2\)。

每个块全部外边都关闭就成为最终的一个分量，故
\[
          \sum_{i=1}^k 2^{-d_i}\le U,\qquad
          2L=\sum_i d_i\ge \frac{k\log(k/U)}{\log 2}.           \tag{3}
\]
对任何整数 \(r\ge0\)，\(r+1-d_i\le 2^{r-d_i}\)，所以也有
\[
                        (r+1)k-2L\le 2^r U.                   \tag{4}
\]
这是 Lean 证明采用的版本。它适用于每一个确定的状态，无须对揭示路径作典型性假设。

## 2　三次方与一个低影响位

**引理。** 任何状态都有
\[
                  I^3\le 4096^2 k U^2.                         \tag{5}
\]
以 \(m\) 归纳。若 \(L<6k\)，取 (4) 中的 \(r=12\) 得 \(k\le4096U\)，用 \(I\le k\) 即可。否则 \(m\ge L\ge6k\)。在 \(2m\) 个子状态上等权平均，记为一横。由 (2)，
\(\bar I=(1-1/m)I,\ \bar U=U,\ \bar k=k-L/(2m)\le(1-3/m)k\)。
按归纳假设和 Hölder 不等式，\(\bar I^3\le4096^2\bar k\bar U^2\)。用
\(1-3/m\le(1-1/m)^3\) 即得 (5)。Hölder 这一步也可只用
\(z^3\le ab^2\Rightarrow3zt^2\le a+2bt^3\) 对 \(t\ge0\) 的等价形式，证明为展开 \((z-tb)^2(z+2tb)\ge0\)。

只要 \(m\ge1\)，总能选到 \(g_e\le I/m\)。由 \(k\le m+U\le2mU\)，
\[
                    g_e^2\le 2^{17}m^{-4/3}U^2 .              \tag{6}
\]
选边规则只看当前状态。两种状态递归各自重新选边。即便每一步选边不同，每个完整赋值仍各有概率 \(2^{-|E|}\)。

## 3　按剩余边数累加方差

对 \(K\) 本身，或者 \(J_s={\bf1}_{K\le s}\)，当前选定位引起的条件均值变化量的绝对值都不超过 \(g_e\)。对后者，变化只能来自关闭时 \(s<K\le s+1\) 的补全，故绝对值至多该层在当前状态的概率 \(b_s\)，平方也至多 \(b_s\)。对 \(K\) 本身，平方至多 \(1/4\)。

给定整数 \(T\ge1\)。当 \(m>T\) 时使用 (6) 并用 \(U^2\le\mathbb E[K^2\mid\text{当前状态}]\)。当 \(m\le T\) 时使用上一段的界。母状态的方差等于两子状态方差的平均加本次变化量的平方，迭代到叶子，利用条件期望的全平均，得
\[
\begin{aligned}
 \operatorname{Var}K&\le T/4+3\cdot2^{17}T^{-1/3}\mathbb EK^2,\\
 F_s(1-F_s)&\le T\Pr(s<K\le s+1)
                   +3\cdot2^{17}T^{-1/3}\mathbb EK^2,           \tag{7}
\end{aligned}
\]
其中 \(F_s=\Pr(K\le s)\)。求和只用 \(m^{-4/3}\le3[(m-1)^{-1/3}-m^{-1/3}]\)。重要之处是每一层只收费一次，即使某一步关闭了边而没有合并任何块也一样。

若 \(c\ge1/2\)，由 \(\operatorname{Var}K\ge(M-1)^2/2\) 以及 \(M^2\le2(M-1)^2+2\)，有 \(\mathbb EK^2\le5\operatorname{Var}K+2\)。在第一式取 \(T=2^{63}\) 即得 \(\mathbb EK^2<2^{68}\)。第二式取 \(T=2^{3w}\) 得
\[
       F_s(1-F_s)< 2^{3w}\Pr(s<K\le s+1)+3\cdot2^{85-w}.       \tag{8}
\]
取 \(w=89,s=1,c=1/2\)，得所称严格正下界。在每个固定整数 \(s\) 上，只要 \(F_s\) 一致远离 \(0,1\)，就有不含顶点数的 \(s+1\) 层正下界。

## 4　相对均值的影响界

为得到所有指数矩，只需把 (5) 的取值范围进一步优化。令
\[
    D(z)=\begin{cases}
          z,&1\le z\le e^3,\\
          e^3(\log z/3)^3,&z>e^3.
          \end{cases}
\]
两支在连接处取值和导数分别相等，后一支二阶导数非正，所以 \(D\) 递增且凹。任意状态有
\[
                         I\le U D(k/U).                         \tag{9}
\]
在第一段用基本界。第二段由 (3) 可知 \(m>1\)，对所有子状态使用归纳假设，按其 \(U\) 加权的 Jensen 不等式给出
\[
 (1-1/m) I\le U D\!\left(\frac{k-L/(2m)}U\right)
      \le U D(k/U)-\frac L{2m}D'(k/U).
\]
因 \(z\log z\,D'(z)=3D(z)\) 且 \(3>4\log 2\)，(3) 保证扣除项至少 \(UD(k/U)/m\)。这证明了 (9)。特别地
\[
                  \min_e g_e \le \frac U m[3+\log(1+m/U)]^3.   \tag{10}
\]
右边关于正数 \(U\) 不减，直接求导即可。

## 5　后段所需的改权比较

固定当前状态。对 \(p\in[0,1]\)，令 \(u(p)\) 是让自由位按 \(p\) 开启时的平均分量数。仍有 \(u(1/2)=U,\ u(0)=k\)。对任意整数 \(r\ge1\) 和 \(0\le p<1\)，
\[
                  u(p)\le e^{-rp/2} k + 2^r U.                 \tag{11}
\]
证明如下。独立概率的有限多线性展开逐项求导，得
\(-(1-p)u'(p)=\mathbb E_p L(X)\)，其中 \(X\) 是补全后的保边集合，\(L(X)\) 计 \(R\) 中两端仍在不同块的边。确实每个偏导的相反数正是忽略该位时两端分离的概率，再乘 \(1-p\) 是此边也未开且两端分离的概率。对每个 \(X\)，将其所有开边固定，再给全部 \(R\) 一次独立公平机会，所得分量数均值不超过 \(U\)，因为只会多开边。因此 (4) 逐状态给出 \(2L(X)\ge(r+1)K(X)-2^rU\)。用 \(u'\le0\) 得
\(u'+(r/2)u\le 2^{r-1}U\)。乘 \(e^{rp/2}\) 后积分即得 (11)。

给 \(\theta>0\)，将公平补全概率乘 \(e^{\theta K}\) 再归一化。条件于其他所有位，一位开启的概率为 \(1/2\) 或 \(p_\theta=1/(1+e^\theta)\)。条件于任何前缀也至少为 \(p_\theta\)。逐位用共同的独立均匀数取样可使改权保边集合包含独立 \(p_\theta\) 子图。故改权的分量均值不超过 \(u(p_\theta)\)。又由凸性 \(\mathbb E[X\log X]\ge\mathbb EX\log\mathbb EX\)，取 \(X=e^{\theta K}\)，得
\[
               \log\mathbb E e^{\theta K}
                    \le \theta\,u(p_\theta)
                    \le \theta(e^{-rp_\theta/2}k+2^r U).        \tag{12}
\]
所有这些式子均适用于揭边过程在给定历史后的状态。

## 6　任意固定指数的尾界

令 \(t\ge1\)，取整数
\[
 A=\lceil e^{100(t+1)}\rceil,\quad
 r=\lceil 2(1+e^{2t})\log(8A)\rceil,\quad
 H=3+\log(1+A2^{r+3}).
\]
有 \(H\ge12,\ A\ge16tH^6\)。例如 \(\log A\le100(t+1)+1\)，因而 \(H\le600e^{2t}(t+1)\)。取对数，\(\log(16tH^6)\le45+19t\le100(t+1)\)。

对任一整数 \(x\ge 2^{r+4}M\)，令 \(B=x\,2^{-(r+3)}\)，所以初始 \(M\le B/2\)。按 (10) 的规则逐位揭示，在首次 \(U\ge B\) 或剩余自由位数 \(m\le Ax\) 时停止。若初始已经 \(m\le Ax\)，直接进入后段。

在停止前，均值鞅一步增量为等概率的 \(\pm g_e\)，并且
\[
        g_e\le b_m:=\frac Bm[3+\log(1+m/B)]^3 .
\]
对 \(m>Ax\)，方括号至多 \(H+\log(m/(Ax))\)，故其六次方至多
\(H^6(m/(Ax))^{6/H}\le H^6(m/(Ax))^{1/2}\)。由积分比较，
\[
       \sum_{m>Ax} b_m^2\le\frac{2B^2H^6}{Ax}.
\]
将停止后的增量补零。因 \(\cosh v\le e^{v^2/2}\)（逐项比较幂级数），逐位条件化给出末值减初值的指数矩上界
\(\exp(\lambda^2\sum b_m^2/2)\)。对正 \(\lambda\) 优化 Markov 界，得到到达 \(B\) 的概率至多
\(\exp[-B^2/(8\sum b_m^2)]\le e^{-tx}\)。没有前段时到达事件为空。

对其余每种停止历史，有 \(U<B,\ k\le Ax+B\)。在 (12) 取 \(\theta=2t\)，由 \(e^{-rp_\theta/2}\le1/(8A)\) 得
\(u(p_\theta)\le(Ax+B)/(8A)+x/8\le3x/8\)。因此后段条件概率
\(\Pr(K\ge x)\le \exp(-2tx+2t\cdot3x/8)\le e^{-tx}\)。
两段合并得到
\[
        \boxed{\Pr(K\ge x)\le 2e^{-tx}
                    \quad(x\in\mathbb N,\ x\ge2^{r+4}M).}       \tag{13}
\]
给定 \(q>1\)，取 \(t=1+\log q\)，对阈值以内用 \(q^{\lceil2^{r+4}M\rceil}\)，以外用几何级数 \(2\sum_{x\ge0}e^{-x}\)。由 \(M\ge1\) 即得 (1)。常数很大，这里强调其不含图的顶点数和边数。

## 7　失效割和任意固定块数的划分

给顶点着 \(a\) 种颜色，\(a\ge2\) 为整数，令 \(d(\sigma)\) 为端点异色的边数。对同色的分量着色，交换求和次序得
\[
            \mathbb E a^K=\sum_{\sigma:V\to[a]}2^{-d(\sigma)}.   \tag{14}
\]
取 \(a=2\)，除去两个常值着色再除以二，即是对非平凡无序割的失效概率求和。取 \(a=s\)，每个 \(s\) 块无序划分对应 \(s!\) 个满射着色，所以跨边不超过 \(r\) 的这类划分数至多 \(2^r\mathbb E s^K/s!\)。特别地，在 \(c\ge1/2\) 时这些界由 (1) 和第 3 节一致控制。

## 8　形式化范围

| 步骤 | Lean 4.33.1 入口 |
|---|---|
| (2) 与条件方差分解 | [FairCube](../lean/FairCube.lean) 的 all_totals、split_var |
| 单边降幅、(4) | [RegionDrop](../lean/RegionDrop.lean) 的 drop_formula，[RegionCount](../lean/RegionCount.lean) 的 expected_isolates、sparse_bound、region_law |
| (5)、(6) | [CubeDrop](../lean/CubeDrop.lean)、[CubicInfluence](../lean/CubicInfluence.lean) 的 Law.cubic、Law.small_bit |
| (7)、(8) | [CubicTail](../lean/CubicTail.lean)、[AdaptiveVariance](../lean/AdaptiveVariance.lean)、[CubeLevels](../lean/CubeLevels.lean) |
| 简单图原题 | [DimensionFree](../lean/DimensionFree.lean) 的 half_second、half_boundary、half_positive |

上述表格核对至第 3 节。第 4 至 7 节的连续估计与任意标号多重图的论证见手证。非平凡半数简单图的二分量上界另见 [GLOBAL](GLOBAL.md)。这些结论本身没有给出无界阶数的半数图，也未排除该可能性。
