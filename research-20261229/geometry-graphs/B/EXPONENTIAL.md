# 分量数的所有固定指数矩，有限递推证明

设非空有限图的各标号边独立公平保留，\(K\) 是分量数，\(U=\mathbb E K\)。允许预先指定一批边开启或关闭。则对每个实数 \(t\ge0\)，有与图和预先指定的状态都无关的常数 \(C(t)\)，使
\[
              \mathbb E e^{tK}\le e^{C(t)U}.                     \tag{1}
\]
特别地，若连通概率至少为一半，每个固定 \(q\ge1\) 均有 \(\mathbb E q^K\le B(q)\)。这也给出失效割和跨块边的计数推论。下面是区别于 [ADAPTIVE](ADAPTIVE.md) 第 4 至 6 节的第二个证明，只在有限立方体上递推，不需要导数、积分或停时。

记号仍是 \(m\) 条未决边、\(k\) 个初始块、其中 \(L\) 条边跨块。\(g_e\) 为揭边时分量数条件均值的单侧变化量，\(I=\sum g_e\)。用到
\[
 \begin{gathered}
 1\le U\le k\le U+m,\quad 0\le I\le k-U,\quad
 (r+1)k-2L\le 2^r U\quad(r=0,1,\ldots),\\
 \bar I=(1-1/m)I,\quad\bar U=U,\quad\bar k=k-L/(2m)
 \quad(m>0),
 \end{gathered}
\]
一横表示所有单边两种揭示结果的平均，见 [ADAPTIVE](ADAPTIVE.md) 第 1 节。记 \(Z=\mathbb E e^{tK}\)。

## 一　任意次数的切线

写 \(D_h=2^{4(h+1)}\)，\(P_h=D_h(2+2^{h+2})\)。对一切整数 \(h\ge0\) 与 \(y>0\)，
\[
                    y^h I\le D_h(k+y^{h+1}U).                   \tag{2}
\]
对 \(m\) 归纳。若 \(y\le1\)，用 \(I\le k\)。若 \(L<2(h+1)k\)，取 \(r=4(h+1)\) 即 \(k\le D_h U\)，也得 (2)。余下 \(m\ge L\ge2\)，置 \(\rho=1-1/m\)。对子状态用参数 \(\rho y\) 的归纳假设后平均，得
\[
 \rho^{h+1} y^h I\le D_h\left((1-(h+1)/m)k+\rho^{h+1}y^{h+1}U\right).
\]
由 Bernoulli 不等式 \(1-(h+1)/m\le\rho^{h+1}\) 即得。只要
\(m\ge U,\ y^{h+1}U\le2^{h+2}m\)，取最小的 \(g_e\) 就有
\[
                           y^h g_e\le P_h.                        \tag{3}
\]

## 二　低密度情形

令 \(A_p f(W)\) 为在已开边 \(W\) 上，再让每条自由边独立以概率 \(p\) 开启，所得 \(f\) 的均值。以下 \(f(W)=k\)。当 \(0\le 2p e^t\le1\) 时
\[
                         Z\le \exp(t A_p f(W)).                   \tag{4}
\]
按未决边归纳。对子状态，记 \(p\) 补全的均值为 \(a,b\)，两者之差在 \([0,1]\)。令 \(v=t(a-b)\in[0,t]\)。由
\(1-e^{-v}\ge v e^{-v}\ge2pv\)，有 \(1+e^{-v}\le2(1-pv)\le2e^{-pv}\)。乘以 \(e^{ta}\) 再除以二正是所需。这个证明无需在改权概率下另建耦合。

固定整数 \(d\ge1\)，令 \(p=1/d\)。令 \(L(X)\) 为在补全结果 \(X\) 下，原自由边中还跨块的数量。按固定次序逐边决定，若一条边在决定前跨块，则它以概率 \(p\) 使块数减少一。最终仍跨块的边在决定前必然跨块。于是
\(A_p f+pA_p L\le k\)。已有的开边只会减少公平补全的块数，故把首节的整数线应用于结果 \(X\)，取 \(r=2d\)，得到
\(d f(X)\le L(X)+2^{2d} U\)。从而
\[
                        2 A_p f\le k+2^{2d}U .
\]
独立重复 \(j\) 轮，每轮都给原来的全部自由边一次机会，已开边保持开启。每轮的公平补全均值至多 \(U\)。结果分布为 \(q=1-(1-p)^j\le jp\) 的独立保留，因此
\[
                         A_q f\le 2^{-j}k+2^{2d}U.                \tag{5}
\]

## 三　显式参数与高密度归纳

选正整数 \(M\ge 2 e^t\)，写 \(H=12M,\ h=H+4\)。选整数 \(a\ge1\)，令
\[
          A=2^a\ge\max(6t,2P_h^2),\qquad C(t)=A^{H+1}.
\]
在 (5) 中取 \(j=6a,\ d=Mj\)，故 \(2q e^t\le1\)，由 (4) 得
\[
                     Z\le\exp[t(k/A^6+A^H U)].
\]
若 \(m\le A^{H+5}U\)，则 \(k\le U+m\le2 A^{H+5}U\)，所以
\[
                          Z\le e^{C(t)U/2}.                       \tag{6}
\]

对 \(m\) 归纳证明所有 \(y\ge A\) 同时满足
\[
 Z\le\exp F_y(U,m),\qquad
 F_y(U,m)= C(t)\big[(1-1/y)U + m/y^{H+6}\big].                  \tag{7}
\]
(6) 已经给出低密度时的全部结论。其余 \(m>A^{H+5}U\)，取 \(z^{H+5}U=2m\)，有 \(z>A\)。对于 \(y>2z\)，
\[
 F_z=C(t)(1-1/(2z))U\le F_y.
\]
所以只需证明 \(A\le y\le2z\) 的 (7)。此时 \(y^{h+1}U\le2^{h+2}m\)，取满足 (3) 的边，写 \(g=g_e\)。两个子状态的 (7) 用同一个 \(y\)，指数分别为母状态指数减去 \(b\) 再加或减 \(v\)，其中
\[
 b=C(t)/y^{H+6}\le1/2,\qquad v=C(t)(1-1/y)g .
\]
由 \(2C(t)P_h^2\le y^{H+2}\) 及 (3)，有 \(2v^2\le b\)。因此 \(e^v+e^{-v}\le2e^b\)。一个初等验证是对 \(x=\pm v\)，
\((1+x)e^{b-x}\ge (1+x)(1+2x^2-x)=1+x^2(1+2x)\ge1\)。
取平均即证 (7)。最后高密度情形用 \(y=z\)，低密度情形直接用 (6)，都给出 (1)。

## 四　形式化

* [PowerInfluence](../lean/PowerInfluence.lean) 证明 (2)、(3)。
* [BiasedCube](../lean/BiasedCube.lean)、[BiasedCost](../lean/BiasedCost.lean)、[BiasedDecay](../lean/BiasedDecay.lean) 证明 (4)、(5) 与独立重复的公式。
* [ExpLate](../lean/ExpLate.lean) 证明 (6)。[ExpBit](../lean/ExpBit.lean)、[ExpScale](../lean/ExpScale.lean)、[ExpInduction](../lean/ExpInduction.lean) 证明 (7)。
* [Exponential](../lean/Exponential.lean) 的 exponential_explicit、uniform_exp、uniform_powers、half_powers 给出 (1)、\(q^K\) 形式和原题半数图的结论。半数情形用 \(\mathbb EK\le 2^{34}\)，它由二阶矩立即推出。上述 Lean 结论使用原题有限简单图的定义，标号重边情形由同一手证给出。

常数远未优化。这些上界对半数条件下的全部阶数同时成立，未决定允许的阶数集合是否无界。
