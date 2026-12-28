# 两个尾部权重与前三项权重的独立多项式检查

定义 \(H=1+c,\ s=a-c,\ b=c+\lambda s\)，其中 \(0\le\lambda\le1\)。check_atoms.py 用标准库的有理数直接相乘后逐幂积分，由此检验下列三个多项式恒等式。
\[
 \begin{split}
 12\int_c^a t H^2(a-t)^2\,dt &=s^2 J_1,\\
 24s\int_c^a tH(a-t)(1+t)\,dt-s^2J_1&=s^2J_2,\\
 J_1+H(1+a)(b-c)(a+b+2c)
   &=(1+a)(1+b)H(a+b+c-1)+1-F(c).
 \end{split}
\]
为看出这是一项恒等式检验，可将积分变量换成 \(t=c+sv\)，积分从零到一。左右两边在 c 上的次数至多四，在 s 上的次数至多五，在 \(\lambda\) 上的次数至多二。相异的五个 c、六个 s、六个 \(\lambda\) 组成笛卡尔积，逐变量使用一元多项式根数界即可。即使 \(s=0\) 时 b 与 \(\lambda\) 无关，检查的参数三元组仍在独立的乘积网格上。另有权重次序的抽查；全区间的次序由 \(b\mapsto H(1+a)(b-c)(a+b+2c)\) 的单调性直接得到。

校验用 check_atoms.py 的 replay 模式和 atoms.tsv。三条恒等式是 ATOMS.md 及 TOPTHREE.md 的代数部分。该检查不代替相应的凸几何推导。
