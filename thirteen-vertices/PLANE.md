# 剩余两深枝的平面内检验

沿用 COMMON.md 的根 R、深枝起点 A、B，及首点平面、投影方向 u 和 \(H=\cos f\)。已核验的 com31.txt 排除 \(f\ge31^\circ\)。以下只考虑 \(f\le31^\circ\)。在首点平面内取与 u 正交的单位向量 e，使用坐标
\[
         x=(u\cdot v)/H,\qquad y=(e\cdot v)/H .
\]
根坐标为 \((1,0)\)，两个孩子写作 \(\rho_i(\cos\alpha_i,\sin\alpha_i)\)，其中 \(|\alpha_i|<90^\circ,\ 0<\rho_i\le\cos\alpha_i\)，这是原阻挡不等式的必要条件。三维体的第三坐标可再剪切使根的第三坐标为零。以下对体心施加的约束都在原三维体上使用，不假定二维影像均匀。

## 浅组和倾角格表

对于平面内与 u 的有符号夹角为 \(z\) 的单位方向，\(|z|\le90^\circ\)，归一化后的最大反投影不超过
\[
 \max\{E(z),\rho_A C_4(|\alpha_A-z|),\rho_B C_4(|\alpha_B-z|)\},
 \qquad E(z)=C_2(\arccos(H\cos z))/H .
\]
第一项来自 R 的其余至多两层后代。利用 \(H\ge\cos31^\circ\)，对 \(H\cos z\) 取下界，对反余弦取上界，对 H 作分母时向下取整。plane_cap.py 把 \(|z|\) 从零到直角以每度 32 格穷尽，右端算 E、左端算 \(C_4\) 下界。得到
\[
          E(z)\le C_4(|z|),\qquad E(0)<1/3 .
\]
根锥分于是要求两个孩子的根向包络至少一个达到三分之一。

## 单支主导

设把一个孩子 A 定向为 \(\alpha=\alpha_A>0\)。若
\[
 \rho_A C_4(\alpha)\ge \max\{1/3,\rho_B C_4(|\alpha_B|)\}
\]
且每个 \(|z|\le90^\circ\) 都有
\[
 \rho_B C_4(|\alpha_B-z|)\le
       \max\{C_4(|z|),\rho_A C_4(|\alpha-z|)\},
\]
则当 \(\alpha\ge6^\circ\) 时，TWO4.md 的 large 证书已足以排除。其输入条件是 \(\rho_A\le\cos\alpha\)、实际最大根向反投影不超过 \(\rho_A C_4(\alpha)\)、各倾斜支撑的上述上界和实际接触坐标。这四点在此全部成立，不使用平面外的支撑约束。

一个简单的充分条件是 \(\rho_B C_4(|\alpha_B|)\le C_4(0)\) 且 A 的根向包络较大。由 \(\log C_4\) 的递增凹性即有 \(\rho_B C_4(|\alpha_B-z|)\le C_4(|z|)\)。

## 分处两侧且两支均有贡献

考虑 \(\alpha_A=\alpha>0,\ \alpha_B=-\beta<0\)。翻转横向使 A 的根向包络不小于 B。先假设 \(\rho_A C_4(\alpha)>C_4(0)\)。存在唯一 \(s\in(0,\alpha/2]\) 满足
\[
            \rho_A C_4(\alpha-s)= C_4(s).
\]
这是因为左边严格下降，右边严格上升，而 \(\rho_A\le1\)。若 \(\rho_B C_4(\beta+s)\le C_4(s)\)，则上面的单支主导成立。事实上，对 \(z\ge s\)，对数凹性给出 B 不超过 \(C_4(z)\)。当 \(-\beta\le z\le s\)，B 的包络不超过在 s 处的值，而 A 不小于在 s 处的值。若 \(z<-\beta\)，直接取 \(C_4(|z|)\)。

否则存在 \(t\in[0,s)\) 使
\[
  M=\rho_A C_4(\alpha-t)=\rho_B C_4(\beta+t)\ge C_4(t).
\]
这个 t 严格小于九度。由 \(\rho_A\le\cos\alpha\) 和六项余弦乘积的对数凹性，
\[
   C_4(t)\le M\le
   \cos^6((180^\circ+t)/6).
\]
两边分别递增、递减。在九度时方向反转的严格间隙由 plane_cap.py 校验。

在此平衡轴，向一侧取支撑时可以完全分离两支。对 \(z\le t\)，上界只需 \(\max(C_4(|z|),\rho_A C_4(|\alpha-z|))\)。因为 \(z\ge-\beta\) 时 B 包络不超过 M，A 不小于 M，余下角度用 \(C_4(|z|)\)。同理对 \(z\ge t\)，只需 \(\max(C_4(|z|),\rho_B C_4(|\beta+z|))\)。于是可把 RAY.md 的两个半域分别估计，参照 ADDITIVE.md。这里只给出支撑分离与角度区间，未在本件中断言平衡情形全部排除。两接触点在投影同侧时也不引用这项分离结论。

plane_cap.py 的 replay 模式校验浅组表及九度比较，并提供五项损坏输入检查。
