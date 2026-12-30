# 两末边与一末边的上限反向传递

使用 JUMP 的初始转向范围和半径传递。每次调用 Jump.propagate 的末尾按下列顺序追加至多三条条件。它们都形如
\[
        r_i\le\max_{j<i}\{\lambda_j r_j\}.
\]

1. 若 \(i=m-2\ge1\)，并且 \(k_i,k_{i+1}\le3\)，取 LIFT 的参数 \(a=0,b=13500,q=3\)。引用 lift135.txt 的完整覆盖。分母为 \(G(t)=\max\{C_3(t),0.0135t\}\)，t 用度数。对 \(0\le t\le180\) 用 720 个四分之一度格。在左端 \(u/4\) 用
\[
  \max\left\{\left\lfloor V\,\underline{\cos}^4\left(\pi\frac{720-u}{2880}\right)\right\rfloor,
          \left\lfloor V\frac{13500u}{4\cdot10^6}\right\rfloor\right\},
 \qquad V=10^8,
\]
其中下划线表示 tree13 余弦下界已还原到实数尺度。分子为右端取 \(C_{k_j}(d_j+(u+1)/4)\) 的向上舍入值。两者都以 V 放大，分子再乘 V 后除以分母，取上整，最后取 720 项最大值。lifted_ratio 使用 \(1+\lfloor(n-1)/d\rfloor\) 实现上整，分子为零时结果亦为零。G 至少为四分之一。角距 \(d_j\) 用 GLOBE 的 graph，超过半周时按半周截断。
2. 取 \(i=m-1\)，按 CUT 的 coefficient 计算 \(q=30^\circ\) 时的系数。需 TRANSFER 的 t30s.txt 和 t30v.txt。
3. 若 \(i=m-1\)、\(k_i\le3\)，且最后一边实际转角的整盒下限至少六度，再用 LINEAR 的 broad 系数。需 lin34.txt。与第二条分别施加，各自可以有不同的最大项。

每一项令 \([a_j,b_j]\) 为当前区间，计算 \(D=\max b_j\lambda_j\)。若 \(D<a_i\) 则矛盾，否则用向上取整的 D 压低 \(b_i\)。若只有一项 j 满足 \(b_j\lambda_j\ge a_i>0\)，则 \(\lambda_j>0\) 且 \(r_j\ge a_i/\lambda_j\)，把该商向下取整后抬高其下限。上下界均在原体内单位计算。代码里的比较先共乘 V。以上每条都是必要条件，多轮按顺序执行保持必要性，不用假定达到不动点。

回放以 backprop.py 的 replay、K 字符串及独立证书文件为输入。原 JUMP 初始域不变。仅用于同一模型中有实际路径的分组，E 作为任意早组的替代仅出现在 LIFT 的先行证明里。单有这一传递规则不能排除一棵树。
