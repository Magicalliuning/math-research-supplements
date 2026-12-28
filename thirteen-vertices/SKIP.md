# 隔一步的可重连阻挡边

考虑 \(K=(k_0,k_1,4)\)，其中 \(k_0\le4,\ k_1\le3\)。取最长根路径首三点 \(R,A,B\)，根模一。除了 B 的四层组之外，其余每个点都从根向下至多四步。设两步转角分别为 \(\alpha,\gamma\)，共同转向余弦为 s，根到 B 的方向夹角为 \(\beta\)。

若 \(|B|\le\cos\beta\)，则可从根直接弱阻挡 B，全部点落在 TWO4 的两组模型内，矛盾。由
\[
    \cos\beta=\cos\alpha\cos\gamma-s\sin\alpha\sin\gamma,\qquad
    |B|\le\cos\alpha\cos\gamma ,
\]
必有 \(s>0\)。当 \(\beta\le6^\circ\) 时，TWO4 的 small 证明中两组各自只用到从其首点至多四步，首点方向相距至多六度且模长不超过一，故同样矛盾。因此
\[
     \beta>6^\circ,\qquad
     \cos\beta<|B|\le\cos^2(\beta/2).
\]
右端由 \(\alpha+\gamma\ge\beta\) 和对数凹性得到。另有 \(3|B| C_4(\beta)\ge1\)。若此式不成立，则 B 组的所有斜向支撑都被根四层包络控制，这是 TWO4 第二节的对数凹性推论。实际最负点须在根四层组内，应用 HEIGHT4 得矛盾。

arc2.py 中的 Skip 只用于上述两步轮廓。它用 SPAN 的角距上界给出两条半径下界，另在 \(\beta\) 全盒不大于六度或 s 全盒非正时排除。单独的形状条件不会排除整类树，使用时须另附完整覆盖。
