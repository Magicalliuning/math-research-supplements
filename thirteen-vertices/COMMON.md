# 两条五层深枝的共同倾角

在十三顶点、根高五的阻挡树中，直径十必有两个不同的第一子点 A、B 各带一条到第五层的路径。两条路径共用根且已经花费十条边，其他根子树深度至多二。A、B 各自带领的整组深度不超过四。

## 投影和阻挡

令单位根为 R。选过原点且包含 A、B 的二维线性平面。若共线，取也包含 R 的平面即可。设 R 在此平面上的正交投影为 \(H u\)，其中 \(u\) 为单位向量，\(H=\cos f\)。阻挡给 \(R\cdot A\ge |A|^2>0\)，所以 \(H>0\)。以下只考虑 \(f>0\)。取单位向量 \(e\perp R\)，使 \(u=R\cos f+e\sin f\)。记两个孩子为 \(P_i=r_i n_i\)，\(n_i\) 为单位向量，令
\[
   c_i=n_i\cdot u,\qquad q_i=r_i/H,\qquad q=\max_i q_i .
\]
由 \(n_i\) 在平面内，\(R\cdot n_i=Hc_i\)，\(e\cdot n_i=c_i\sin f\)。所以
\[
  0<q_i\le c_i\le1,\qquad
  P_i\cdot(R\cos t+e\sin t)=Hq_i c_i\cos(f-t).
\]

## 支撑的统一上界

法向为 \(R\cos t+e\sin t\)，角度 \(|t|\le90^\circ\)，令 \(\delta=|f-t|\)。记 \(T(t)\) 为最大反投影的上界。根及其他浅组只贡献 \(C_2(|t|)\)。对 A、B 两组分别使用 \(r_i C_4(\arccos(c_i\cos\delta))\)。当 \(\delta\le90^\circ\) 时，两个贡献都不超过
\[
  H\max_{0\le v\le q}v C_4(\arccos(v\cos\delta)).
\]
这里先以 \(q_i\) 代 \(c_i\)，再取 \(v=q_i\)。当 \(\delta\ge90^\circ\) 时，可用 \(Hq C_4(\delta)\)，两式在直角相接。整个上界对 \(q,\delta\) 分别非减。

写 \(z=v\cos\delta=\cos a\)。乘积 \(z C_4(\arccos z)\) 在 \(z\le\cos30^\circ\) 时随 z 增大，在 \(z\ge\cos30^\circ\) 时随 z 减小，因为它对 a 的对数导数为
\(-\tan a+\tan((180^\circ-a)/5)\)，此处导数用弧度。最大值为 \(27/64\)。所以当 \(q\cos\delta\le\cos30^\circ\) 时可直接在 q 处评价，否则可用 \(27/(64\cos\delta)\) 控制该最大值。正余弦区间有重叠时也可采用后一界，但分母下限必须为正。common.py 用单调余弦表二分外包反余弦。

## 射线矩

设 \(f\in[l,u]\)，\(q\in[g,h]\)，检验 \(0\le t\le l\)，\(t<90^\circ\)。取
\(X=R\cdot v+(e\cdot v)\tan t,\ Y=e\cdot v\)。
选择 \(q_i=q\) 的实际孩子。由 \(c_i\ge q\) 可沿原点缩放到
\[
  0<b<1,\qquad b\le\cos u\,g^2\cos(u-t)/\cos t .
\]
此时横向坐标为 \(b\cos t\sin f/\cos(f-t)\)，可用 \(b\cos t\sin l/\cos(l-t)\) 作下界。朝同层轴点插值后应用 RAY.md。

具体取 \(H\le\cos l,\ q\le h,\ \delta\le\max(|l-t|,|u-t|)\)，以所得 \(T(t)/\cos t\) 为反投影上界。若 \(3T(0)<1\)，直接由根锥分排除。正、负横投影的支撑线由法向 \(t-\phi,t+\phi\) 得出，分别有常数项 \(T(t\mp\phi)\cos t/\sin\phi\)，斜率绝对值 \(\cos t\cos(t\mp\phi)/\sin\phi\)。只在合成角不超过直角时取用，积分与舍入均按 TWO4.md 和 JOINT.md 的整数公式。

本引理给出一项二维排除测试。须另有 common.py 的完整覆盖才能排除具体的倾角区间。用 common.py 的 replay 模式、起始角整数度数和文件名回放，初始闭盒为起始角至直角，及 q 从零至一。
