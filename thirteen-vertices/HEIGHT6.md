# 十三顶点阻挡树的根高至少六（整域回放依赖表）

本件是将以下几何引理及证书合并的归约。结论以每项引理和相应整域证书都成立为前提。只作独立交叉核验，无优先权主张。

取均匀、实心、三维凸多面体，体心为零，恰有一个严格不稳定顶点。按 SWEEP 取任意合法弱阻挡树，以根长为一。树高、直径都按边计。HEIGHT4 已排除根高小于五。以下反设根高为五。

1. 只有一个根子树含有第五层点时，取该子树的首点为 B。全部点分成从根至多四步和从 B 至多四步的两组。TWO4 的两份证书按第一步是否超过六度穷尽，矛盾。
2. 若至少两个根子树含第五层点，它们的两条根路径只共根，占去十二条边中的十条。因此恰有两条这样的根子树，直径十。记它们的首点为 A、B。即使剩余两条边都在同一子树内，A、B 组各自从首点起仍至多四步。其余各点从根至多两步。允许两深枝内各有多个第五层点。
3. 取包含 A、B、原点的线性平面。若两首点共线，取同时包含根的平面。根在其上的投影长度 H 非零，因为根与 A 的内积为正。COMMON 的全域证明排除投影倾角 \(f\ge31^\circ\)。对剩余区域可用 PLANE 的浅组支持表。
4. 以根投影方向为零度，两个首点投影模长除以 H 后记为 \(\rho_i\)，有 \(0<\rho_i\le\cos a_i\)。按 \(m_i=\rho_i C_4(|a_i|)\) 由大到小排序，平手任选。翻转横坐标使首角非负。根锥分和浅组表给 \(m_1\ge1/3\)，六余弦界给两幅度至多 \(27/64\)。因此两个有符号角与两个幅度必属于 TWOPLANE 的 same、cross 初始闭盒之一。零角及平手只导致覆盖重叠。
5. near 叶由 NEARSHIFT 处理。known 叶先用 PLANE 判定由单支主导（TWO4 的 large）或两支在异侧平衡。后一种情形两角绝对值都至少四度。BALANCE 的 plus、minus 用同一个真实的平衡角和分割函数，故两份覆盖可按 SLICE 联用，无须两侧选出相同的闭盒。one 叶直接用 RAY，two 叶按相同主轴和同一分割线应用 SLICE。TWOPLANE 的支撑收缩所引 NEARSHIFT 只依赖浅组界和自身的两阶段证书，未预设四维覆盖结论。
6. 两个初始盒都必须全验。同侧的 1,072 叶由 29 near、1 known、1,042 one 组成。异侧的 4,644 叶由 74 near、2 known、963 one、3,605 two 组成。所有二分均为闭区间相接，整盒使用向外舍入。合并这两份覆盖给出矛盾。

由此上述依赖若全通过，十三顶点时每棵合法阻挡树的根高至少为六。这里没有对其他顶点数作推断。投影坐标仅用于在原三维均质体上构造截面和法向，未赋予平面影像均匀面密度。

## 独立回放次序

    python3 -O height4.py replay height4.tsv
    python3 -O pair44.py replay small p44s.txt
    python3 -O pair44.py replay large p44l.txt
    python3 -O common.py replay 31 com31.txt
    python3 -O plane_cap.py replay plane.tsv
    python3 -O nearshift.py replay shifted.txt
    python3 -O balance.py replay plus 4 bal4p.txt
    python3 -O balance.py replay minus 4 bal4m.txt
    python3 -O twoplane.py same ts1.txt
    python3 -O twoplane.py cross tx2.txt

四维盒的格体积每份为 3098250116640000000000。可用 two_bad.py 分别检查同侧及异侧的损坏输入。回放检查几何叶和分割，解析推导需另审。树清单扣减单独见 open09b，根高下界本身不依赖直径八末组的数值件。
