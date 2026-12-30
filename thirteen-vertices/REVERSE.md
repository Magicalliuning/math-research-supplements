# 以路径后端为顶点的反向射线矩

沿用 CHAIN、BENDS、GLOBE 的分组与角度。设路径一段的前、后两点分别为 Q、A，夹角 \(\alpha\in[l,u]\subseteq[0,90^\circ]\)。要求 \(l>0\) 且 A 的半径下限为正。A 方向的单位向量记为 n，取朝 Q 方向的大圆单位切向 e。选有符号角 z，令
\[
   v_z=n\cos z+e\sin z,\qquad
   X(v)=\frac{v_z\cdot v}{r_A\cos z},\qquad Y(v)=\frac{e\cdot v}{r_A}.
\]
此时 A 的投影为 (1,0)。要求 \(|z|<90^\circ\)，且 \(\max(|l-z|,|u-z|)<90^\circ\)。对半径比，记 c 是由必要条件 \(r_A\le c r_Q\) 得到的上界。普通边使用 \(\cos l\)，BRIDGE 的首弦使用 \((1+\cos l)/2\)。记下限、上限分别有下划线、上划线，则
\[
 T=\max\left(1/c,\ \underline r_Q/\overline r_A\right)
       \le r_Q/r_A.
\]
在 Q 和原点之间取到 \(X=b\) 的接触点，其中
\[
  b=\min\left(1-10^{-8},
        T\frac{\cos(\max(|l-z|,|u-z|))}{\cos z}\right).
\]
对应的 Y 至少为
\[
        w=b\cos z\,\sin l\,/\,\cos(\max(0,l-z,z-u)).
\]
这些量向下取整。若高度非正或横向下界非正，放弃这一项。用 RAY 的插值可把横坐标准确减至 w。此处允许 Q 的正投影超过 A。

对任一有符号 t，设 \(S(t)\) 是 \( -v_t\cdot v/r_A\) 的上界。按归一化后的各组半径和反投影界直接取最大。调用转向表时使用原弧的 end 参数和偏转 \(-t\)，因为原弧在 A 处的前进切向恰为 \(-e\)。用 BRIDGE 时组零可用 lens。主轴的负向上界取 \(a=S(z)/\cos z\)。在 \(X=-s\) 上，令 \(t=z-\phi\) 或 \(z+\phi\)，则分别有
\[
        \pm Y \ \le\ \frac{\cos z}{\sin\phi}
                        ( S(t)- s\cos t).
\]
只用 \(|t|\le90^\circ,\ 0<\phi<90^\circ\)。截距向上、斜率向下，除以 \(1+s\) 后为 RAY 的非增外包。沿用 pair44.py 的二段有理积分，或在 \(3a<1\) 时直接由锥分排除。

## 编码

保留原先全部轴和 SPAN 编号，追加 \(6m+8(i-1)+j\)。i 是后端编号，从一开始。j 从零起依次为 0、8、14、20、负六、负十二、负十八、二十六度。只接受 core。其余条件指令与 CHAIN 相同。reverse.py 用于 11334 在 BRIDGE 窗口中的非重连分支。Reversed 也可和普通路径的模型结合，须另指定初始域、归一化与几何前提。只有整域回放成立后，才可结合同一分组的别的分支扣除树形。
