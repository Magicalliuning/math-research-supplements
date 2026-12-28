# 四度小角帽的中心允许平移八度

两个首点 A、B 的有符号平面角分别为 \(\alpha_1,\alpha_2\)，以 PLANE.md 的 u 为零度。若存在 \(|z|\le8^\circ\) 使两角都在 \([z-4^\circ,z+4^\circ]\)，可按下法排除。等价条件是
\[
   \max(|\alpha_1|,|\alpha_2|)\le12^\circ,\qquad
   |\alpha_1-\alpha_2|\le8^\circ .
\]
等价性可由三个区间 \([-8,8]\) 和 \([\alpha_i-4,\alpha_i+4]\) 的两两相交得到。

沿用 NEAR4.md，改用平面内旋转 z 后的方向 \(u_z\)，记 \(H_z=H\cos z\)。由 \(f\le31^\circ\)，根与新轴夹角不超过三十二度。在以 \(X=u_z\cdot v/H_z\) 为轴向坐标时，浅组反支撑至多为 \(C_2(32^\circ)/\cos32^\circ<1/3\)，取最负投影的点必来自深枝。两个孩子的模长仍至多 H，故反支撑上界取 \(D/\cos8^\circ\)，其中 \(D=C_4(4^\circ)\)。至少一个孩子模长达到 \(H_z/(3D)\)。

当 \(f\ge18^\circ\) 时，仍取原首点平面的法向 n，横向采用
\[
              Y=X\tan f/\cos z-n\cdot v/H_z .
\]
因此接触点下界 b、w 与 NEAR4 第一节相同。对 \(\phi\) 的支撑常数用
\[
         \max\{C_4(4^\circ+\phi)/\cos8^\circ,
                        C_2(32^\circ+\phi)/\cos32^\circ\}.
\]
正侧斜率下界不变，负侧改用 \(\cot\phi-\tan31^\circ/\cos8^\circ\)。nearshift.py 的 initial 先检查两项倾角的余弦比较，再检验这个分支。

在 \(f\le18^\circ\) 时，根与新轴夹角不超过二十度。NEAR4 第二节只需将十八度换成二十度，较长孩子的模长下界为 \(\cos20^\circ/(3D)\)。其余条件并未改变，回放单独文件以使用正确的横向支撑。这里仅给出数值检验前提，需经完整覆盖才能用于排除。
