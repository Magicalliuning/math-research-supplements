# 两个平面投影角都不超过四度

沿用 COMMON.md、PLANE.md。根是单位向量 R，两条深枝由 A、B 开始，另有从 R 出发深度至多二的浅组，含 R。首点平面的单位方向 u 是根的投影方向，\(H=\cos f,\ f\le31^\circ\)。假设两个孩子相对 u 的角度绝对值都不超过四度，不限同侧或异侧。记 \(D=C_4(4^\circ)\)。

## 从 R 出发排除较大倾角

以 \(X=u\cdot v/H\) 为轴向坐标。两个孩子都有长度至多 H。根在高度一，故有反投影至少三分之一。浅组只能给 \(C_2(31^\circ)/\cos31^\circ<1/3\)。两深枝的反投影不超过 D，所以其中有一个孩子的长度至少 \(H/(3D)\)。

假设 \(18^\circ\le f\le31^\circ\)。取单位法向 n 使 \(R=Hu+n\sin f\)，横向坐标为 \(Y=X\tan f-n\cdot v/H\)，根在 \(Y=0\)。上述孩子沿原点缩放后可作接触点，任取
\[
 0<b\le\cos4^\circ/(3D),\qquad 0<w\le b\tan18^\circ .
\]
沿 \(u\cos\phi\pm n\sin\phi\) 的反投影除以 H 至多为
\[
  T_\phi=\max\{C_4(4^\circ+\phi), C_2(31^\circ+\phi)/\cos31^\circ\}.
\]
于 \(X=-v\) 的非正截面，横向两侧的影支撑分别不超过
\[
  \frac{T_\phi/\sin\phi-(\cot\phi+\tan18^\circ)v}{1+v},
  \qquad
  \frac{T_\phi/\sin\phi-(\cot\phi-\tan31^\circ)v}{1+v}.
\]
舍去斜率不合条件的项。near4.py 的 first 用这些支撑、D 及上述接触点执行 RAY 的八段整数积分。由此只余 \(f\le18^\circ\)。

## 以较长孩子为锥顶

令 \(r=\max(|A|,|B|)\)，取较长的一个为 P。于是
\[
       r\ge r_0=\cos18^\circ/(3D),\qquad
       H_P=u\cdot P/r\ge\cos4^\circ.
\]
以 r 为模长单位，从 P 作锥分，改用 \(X=u\cdot v/(rH_P)\)。两枝中所有点从相应首点向下至多四步。沿与 u 夹角 \(\phi\) 的任意轴，其对 r 的反投影比至多为 \(C_4(4^\circ+\phi)\)，浅组用 \(C_2(18^\circ+\phi)/r_0\)。在 \(\phi=0\) 时，后者小于 \(\cos4^\circ/3\)，故取到实际 \(a=-\min X\) 的点在两枝之一，且 \(1/3\le a\le D/\cos4^\circ\)。

从该枝首点到最负点的第一步终点 Q，记其模长除以 r 为 s，与 u 的夹角为 q。于是
\[
      aH_P\le s C_3(q),\qquad
      s\le\max\{0,\cos((q-4^\circ)_+)\}.
\]
与 TWO4.md 的 small 一样，给定 q 与 a 的闭盒，第一项和第二项可判空。否则只在 \(4^\circ<q<90^\circ\) 时取横向单位方向 e 沿 Q 的横向投影，令 \(Y=e\cdot v/r-X(e\cdot P/r)\)。缩放 Q 并朝轴线插值，取
\[
       0<b<1,\qquad b\le a\cos q/C_3(q),\qquad
       0<w\le b(\cos4^\circ\tan q-\sin4^\circ).
\]
两侧共同的影上界为
\[
 \frac{\max\{C_4(4^\circ+\phi),C_2(18^\circ+\phi)/r_0\}/\sin\phi
       -v(\cos4^\circ\cot\phi-\sin4^\circ)}{1+v}.
\]
以上均施加在原来的三维体上。第二次选择锥顶并未删除 R 或改变体心。

near4.py 的 replay 模式先做第一步，再对 near4.txt 的 943 个闭盒调用第二步。角度格和整数舍入均沿用 pair44.py。该证书只排除两投影角都小的区域，不作整树排除。
