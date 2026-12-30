# 十三顶点解析下界的独立复核路线

## 研究对象

把三维均匀实心凸多面体的体心移到原点。对各非根顶点 v 取父点 p，要求 \(p\cdot v\ge |v|^2\)。父点模长严格较大。若严格不稳定顶点唯一，最长向量就是根，任选合法父点都形成一棵弱阻挡树。以下直径、根高按此树边数计。各树可有多种阻挡选择，清单中的余项也未必能由多面体实现。

以下只复核本项目的有限证书。计数回放验证树形归类和集合差，几何排除论证还要另读所列手稿。请先按 README 展开大文件，再从本目录运行各项检查。

## 1. 直径与高度

按 DIAMETER9.md 列出的十个回放逐一核验。直径至多八的四个高度分支分别由 44、334、1234 和 01234 覆盖。解析依赖摘要如下。

| 文件 | 使用的必要条件 |
|---|---|
| SWEEP.md、HEIGHT4.md | 弱阻挡的余弦乘积、体心锥分、低高度排除 |
| SHADOW5.md、RAY.md、WIDTH.md | 截面的倒径凸性、径向积分、截面混合面积下界 |
| QUARTER.md | 四层外必须有同一顶点承担足够大的反投影 |
| CHAIN.md、BENDS.md、SPAN.md | 按最长路径分组、共同转向、跨弧投影与半径传递 |
| TWO4.md、TRANSFER.md、LINEAR.md | 两个四层组及其对上游组的可传递上界 |

另按 HEIGHT6.md 的十个回放逐一核验。计十二条树边可知，根高五时有两个独立深枝的情形，除了这两枝之外只剩两条边。沿两首点平面投影、用同一分割线的两次截面矩检验，排除这个高度。投影从未被当成一块均匀平面薄片。

## 2. 从 12,486 种树到基础余表

tree13.py 同时检查无标号有根树的两两不同和总数递推。每种树的分组从全部最长根路径中按字典序选最小者。清单依次记录树的前序深度串、根高、直径和实际组深度最大值串。

除第 1 节外，根高六或七的直径九分支需 transfer244.md、CUT.md。所有命令均只读。

~~~sh
python3 -O trans_model.py replay 244 30 h6d9b.txt
python3 -O cut44.py replay 1144 30 h7d9e.txt
python3 -O open09.py replay open09.tsv
python3 -O cumulative.py replay b open09b.tsv
python3 -O high6.py replay high6.tsv
python3 -O posthigh.py replay - open997.tsv
~~~

open09 的 1,031 行已纳入 244、1144 等额外排除。再由根高五的两深枝删 29 行至 1,002 行。按 HIGH6.md 将高点影响传递到截面，排除 054 的五行，剩 997 行。

## 3. 根高七、直径九的两组覆盖

LIFT.md 给出末两步的支撑外包，BACKPROP.md 反传给前置半径。ONE6.md 把 1334 化为角度与半径的二维覆盖。另一路是 FINE.md 的 2234 全域。

~~~sh
python3 -O lift.py replay 0 13500 3 lift135.txt
python3 -O one6.py replay 0 1000 six_0_1000.txt
python3 -O posthigh.py replay 1334 open946.tsv
python3 -O fine.py replay 2234 h7d9l.txt
python3 -O posthigh.py replay 2234,1334 open771.tsv
~~~

在 997 行内两组分别命中 51、175，交集为空。后二项依赖 453,851 叶全验。若两组排除均成立，则根高七、直径九只余 0123456723412。由 ORDERED.md，它的真实三个最大深度表是 210-321-000-432。按 LAST.md 还要分别处理末弦的窗外与余域。窗外成功时仍不可扣除该树。

## 4. 根高八、直径九

BRANCH8.md 区分重连和非重连。前者需要第 3 节中不同组合的结论。后者从 TWO6.md 的闭窗口开始。

~~~sh
python3 -O outer6.py replay outer6a.txt
python3 -O outer_bad.py outer6a.txt
python3 -O lens_regress.py
~~~

窗口内的依据是 BRIDGE.md、REVERSE.md、REVERSE_CUT.md 以及 MORE.md。第一条弦只满足两步的半径上限。缺少窗口内全验时，单凭窗口外的 544 叶不能排除任何一组。一个损坏指令的拒绝只检验拒错能力，不证明未损坏文件的完整性。


## 5. 整桥和末弦的独立回放

~~~sh
python3 -O returns_more.py replay revmore.txt
python3 -O more_bad.py revmore.txt
python3 -O posthigh.py replay 1334,10334 branch8a.tsv
python3 -O posthigh.py replay 2234,1334,11234,10334 branch8b.tsv
python3 -O rank_table.py replay open09.tsv rank09.tsv
python3 -O last.py replay 14,28,45,77 lastout2.txt
python3 -O obtuse.py replay obtuse.txt
python3 -O topbox.py replay topw.txt
python3 -O top_bad.py window topw.txt
python3 -O top_bad.py obtuse obtuse.txt
python3 -O posthigh.py replay 2234,1334,2304 open770.tsv
python3 -O posthigh.py replay 2234,1334,2304,11334 open593.tsv
~~~

整桥 146,483 叶。先用第 4 节的窗口外 544 叶，再用整桥。重连还须看分组。branch8a 使用 1334 和 10334，余 811。branch8b 另用 2234 和 11234，余 595。两步末弦的三片依次为 5,107、80、1,259 叶，见 TOPBOX.md。在 595 行内再去掉 2304 唯一一行以及 01304 唯一一行，得到 593。按 HEIGHT8D9.md，其中所有直径九的树都须有至少八的根高。**这条结论需要 2234 的整域通过**。两个整域文件为 h7d9l.txt 和 revmore.txt，二者不可替代。

## 6. 绕开 2234 的另一条核验路线

~~~sh
python3 -O obtwide.py replay obtwide.txt
python3 -O wide_bad.py
python3 -O joinrank.py replay alone join0
python3 -O joinrank.py replay bridge join1
~~~

按 JOINRANK.md，先用 2324 钝角的 83 叶，随后复用第 5 节的末弦窗外和闭窗内证书。对 open946 逐项并组，join0 余 913。合并整桥和重连处理后 join1 余 777。每次回放同时核对后缀 .tsv 的余项和 .removed 的扣除项。JOINRANK 的钝角覆盖不能用只适用单树秩的 80 叶代替。

## 7. 直径十、根高六的窗口

~~~sh
python3 -O cord44.py replay cord44a.txt
python3 -O low44.py replay low44b.txt
python3 -O cord_checks.py
~~~

CORD44.md 依赖第 1 节两个四层组的覆盖。它给出 52 行共同的两步角必要条件，不减少任一余表的行数。所有计数均以十三个顶点、无标号有根树、树边距离为准。

## 8. 补充交叉核验

WJOIN.md 将并组秩放宽，给出不引用 2234 的另一条 653 行路线。它对 593 行结论没有额外依赖。另附 STRICT2234.md 的可选字节检查，处理外审发现的一处换行兼容性。原始数值文件保留，几何判据和格体积不变。

主结论及各分支的依赖见 RESULT.md。运行下行可比较不同扣除次序得到的树集合及直径、根高矩阵。它还读取第 6、8 节的余表，检查较宽清单与主清单的包含关系。

    python3 -O ledger593.py
