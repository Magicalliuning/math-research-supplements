# 多边形极大误差的一个边界检验

此检验针对 [极大体归约](https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/blob/c78a11b3a7e0f7b791958259a5fac28674249b93/docs/WORST_BODY.md) 与 [逐法向条件](https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/blob/c78a11b3a7e0f7b791958259a5fac28674249b93/docs/NORMAL_FIBERS.md)，只用于 \(d=2,n=3\)。它能排除某个形状成为全局正误差极大体，单独不能证明这个形状可混合。

将凸多边形 \(K\) 平移到重心零。记顶点 \(v_i\) 逆时针排列，边 \(E_i(s)=v_i+s d_i\)，\(d_i=v_{i+1}-v_i\)，\(0\le s\le1\)。假如达到了正的极大误差 \(R\)，则存在连续函数 \(\phi\) 和非零半正定二次型 \(Q\) 满足
\[
 \int_K\phi=0,\qquad \phi(v_i)\ge0,\qquad
 \int_0^1\phi(E_i(s))w(s)\,ds\ge0
\]
对每条边上的连续凸函数 \(w\) 成立，且对任意 \(x+y+z=0\) 的体内或边界三点有
\[
            \phi(x)+\phi(y)+\phi(z)\le -R(Q(x)+Q(y)+Q(z)).
\]
故给出一族零和三点，其三边缘之和在内部为正常数密度、在各开边上为非负连续凸密度、顶点质量任意非负，就会导致矛盾。

## 方向选择

给内点 \(x\)，取 \(D_x=K\cap(-x-K)\)。因重心零有 \(-x/2\in{\rm int}\,K\)，这也可由原稿的扇形均值式与内点得到。选不垂直于任何边的方向 \(q\)，在 \(D_x\) 上最大化 \(q\cdot y\)，再令 \(z=-x-y\)。除去有限条退化线上的 \(x\)，极值唯一且分两种情况。

* 如 \(y,z\) 中有一个顶点 \(v_i\)，另一个为内点，则对 \(dx\) 计半份。该情形等价于 \(x\in K\cap(-v_i-K)\) 且 \(q\) 或 \(-q\) 落在该顶点的外法锥内部。交换两个内点的变换 \(x\mapsto-v_i-x\) 保面积并保持选择。因此内点总边缘在这一区域恰为 \(dx\)。
* 如两者分别在不平行的两开边内部，则对 \(dx\) 计一份，内部仍只有 \(x\)。给定无序边对 \(i,j\)，该交点被选取当且仅当 \(q\cdot d_i,q\cdot d_j\) 同号。这由极值点处两条约束的外法向分别为 \(N_i,-N_j\) 得到，交换两边即同时变号。

所以各开边上相对 \(ds\) 的密度为
\[
  w_i(s)=\sum_j \alpha_{ij}|\det(d_i,d_j)|
       \,|\{t\in[0,1]:-E_i(s)-E_j(t)\in K\}|.
\]
这里 \(\alpha_{ij}\) 为同号指示量或其对若干方向混合后的均值。每个长度可由有限个仿射下界的最大值和仿射上界的最小值计算。在断点两侧比较极限和斜率，连续且斜率不减就是所需条件。只须考虑投影符号不变的有限方向区间，每区间取一个代表。

## 较宽的固定权重检验

给顶点分量各一个系数 \(c_i\)，给不平行边对各一个系数 \(\alpha_{ij}=\alpha_{ji}\)，均非负。令 \(w=-x\)。要求内部密度
\[
 \sum_i c_i{\bf1}_{v_i+K}(w)+
 \sum_{i<j}\alpha_{ij}{\bf1}_{E_i+E_j}(w)
\]
在 \(-{\rm int}\,K\) 为正常数。第二项只取不平行边对。对与开区域相交有正长度的每一条 \(v_i+E_j\)，逐条要求下式为零就足够，
\[
 c_i+\alpha_{ij}\operatorname{sgn}\det(d_j,d_i)
        -\alpha_{i-1,j}\operatorname{sgn}\det(d_j,d_{i-1})=0.
\]
平行项取零。该式计算横穿这条线从右到左的密度增量。多条线重合时逐条消去可以强于必须的总和条件。代码归一化只给参与过约束或有内部支持的变量正权。每个参与跳变的顶点都有正面积的内部支持，参与非退化边对跳变的平行四边形也有正面积支持。故归一化确实排除了零密度。

## 计算范围

[方向程序](angle_test.py) 和 [固定权重程序](pair_test.py) 使用分数断点、整数约束和 [精确的原始解或对偶解检查](exact_phase1.py)。两者在同一组 12 个测试凸包中只对 `lens`、`oblique` 通过。它们是测试多边形名称。按各自种子运行 150 和 75 轮随机凸包实验，跳过三角形及更少顶点的情形，分别记录 123 和 60 次不可行。见方向日志与固定权重日志。这些数字不代表反例数。检验没有穷尽随内点改变的权重，也没有穷尽 [逐法向条件](https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/blob/c78a11b3a7e0f7b791958259a5fac28674249b93/docs/NORMAL_FIBERS.md) 允许的其他测度。

~~~sh
source verification/env.sh
job python3 -B A/angle_test.py 150
job python3 -B A/pair_test.py 75
~~~
