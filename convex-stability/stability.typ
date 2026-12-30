#set document(author: "Liuning Peng", title: "对称内核的扰动与凸体的完全混合", description: "平面、四维和奇数维的定量结论，附平面规范的双约束耦合。")
#let ink = rgb("182d39")
#let teal = rgb("11685e")
#let light = rgb("eaf4f1")
#let grey = rgb("425866")
#let hair = rgb("b5c9c8")
#let ui = ("DejaVu Sans", "Noto Sans CJK SC")
#let small(body) = text(font: ui, size: 9.0pt, fill: grey, body)
#let lead(body) = text(font: ui, weight: "bold", fill: teal, body)
#set text(font: ("Libertinus Serif", "Noto Serif CJK SC"), size: 12.0pt, lang: "zh", region: "CN", fill: ink)
#set par(justify: true, leading: 0.83em, spacing: 1.17em)
#set page(paper: "a4", margin: (top: 23mm,bottom: 21mm,left: 23mm,right: 23mm),
  header: context [
    #small[概率与凸几何 #h(8pt) / #h(8pt) 完全混合] #h(1fr) #small[公开研究稿 · 增订 #h(6pt) · #h(6pt) 2026 年 12 月 28 日]
    #v(3pt)
    #line(length: 100%,stroke: 0.55pt+hair)
  ],
  footer: context [
    #line(length: 100%, stroke: 0.45pt+hair)
    #v(2pt)
    #small[Lean 4.33.1 #h(7pt) · #h(7pt) 十一条主声明的证明导读] #h(1fr) #small[#counter(page).display("1") #h(3pt) / #h(3pt) #counter(page).final().first()]
  ])
#show math.equation.where(block: true): set block(above: 0.93em,below: 0.93em)
#show heading.where(level: 1): set text(font: ui,size: 18pt,fill: ink,weight:"bold")
#show heading.where(level: 2): set text(font: ui,size: 13.1pt,fill: teal,weight:"bold")
#show heading.where(level: 2): set block(above: 1.2em, below: 0.55em)
#let section(n,title) = [
  #text(font:ui, size:10.2pt, fill:teal,weight:"bold")[#n]
  #v(1.5mm)
  #heading(level:1)[#title]
  #v(1.5mm)
]
#let note(body) = block(width:100%,inset:(x:11pt,y:8pt),fill:light,stroke:(left:2pt+teal),radius:1pt)[#body]
#let src(body) = block(width:100%,inset:(top:3pt,bottom:2pt))[#small(body)]
#let av = math.op("av")
#let pr = math.op("pr")
#let foot(body) = [#v(1fr) #src(body)]
#let tag(x) = text(font:ui,weight:"bold",size:9.2pt,fill:teal,x)
#let T(label,txt) = [#lead[#label] #h(3pt) #txt]
#v(5mm)
#text(font:ui,size:9.2pt,weight:"bold",fill:teal,tracking:0.5pt)[Liuning Peng　/　完全混合的局部稳定性]
#v(3.2mm)
#text(font:ui,size:23.5pt,weight:"bold")[对称内核的扰动与凸体的完全混合]
#v(2.3mm)
#text(size:13pt,fill:grey)[平面、四维和奇数维的定量结果，附平面规范的双约束耦合]
#v(6.6mm)
#lead[摘要]　给定一个凸体上的均匀概率，能否安排若干个同分布的随机点，让它们的平均位置几乎必然落在凸体重心？下文从中心对称内核出发，给出加入零重心扰动后仍能保持该等式的显式范围。

四组稳定性结果共用一个积分判据。在平面，正方形的证明利用仿射下界，一般对称内核则采用截面与接触点分块。四维和奇数维使用缩放平移、反射及带误差的弦不等式。由此得到允许扰动的显式阈值。扰动可以含原子，坐标可以相关。另有一条平面定理在同一联合律上同时控制向量和与三个规范值之和。
#v(2.5mm)
#note[
  #lead[共同结论]　设边缘律为 $nu$，重心为 $b(nu)$。在各节规定的条件下，存在联合概率 $pi$，满足
  $ X_i tilde.op nu quad (1 <= i <= n), quad pi (sum_(i=1)^n X_i = n b(nu)) = 1. $
  每个 $n$ 可以使用不同的联合律。同一联合律中的各个点允许相互依赖。
]
#v(2mm)
#text(font:ui,size:10.4pt,weight:"bold")[四组扰动结论的适用范围]
#v(1mm)
#table(
  columns: (1.14fr, 1fr, 1.28fr, 1.74fr),
  fill:(i,j)=>if j==0 {light} else {none},
  stroke:(x,y)=>(bottom:0.44pt+hair), inset:(x:5pt,y:6pt),align:left+horizon,
  table.header([#tag[内核]],[#tag[份数]],[#tag[扰动比上限]],[#tag[外体条件的要点]]),
  [平面正方形],[$n >= 3$],[$1/56$],[同重心，$49|H| >= 48|K|$],
  [平面对称体],[$n >= 3$],[$frac(25(1-a/2)^2,3026)$],[见 E1 至 E4],
  [四维对称体],[$n >= 5$],[$1/375000$],[夹层条件与体积界],
  [奇数维对称体],[$n=d+1$],[$1/L_d$],[$d >= 3$，夹层与体积界],
)
#src[扰动比为加入质量与原质量之比。精确假设见第 1、8 节。平行四边形的面积条件另由仿射下界推出。]
#v(1mm)
#lead[结论边界]　这十一条声明给出明确的充分条件。它们没有覆盖任意非对称凸体，也不主张表内常数最优。平面规范一节的边缘取在由原凸体构造的对称化区域上。
#foot[本稿汇集五组既有结果的十一条经核验声明。第 11 节列出定理名和公开的 Lean 证明源码。]
#pagebreak()

#section("01　/　陈述与统一判据","何种边缘能够共用一个常和耦合")
设 $C subset.eq RR^d$ 是有内点的紧凸体。以 $|C|$ 表示 Lebesgue 体积，$U_C$ 表示限制在 $C$ 上再除以 $|C|$ 的概率。若联合律的所有边缘都为 $nu$，且坐标和几乎必然等于 $n b(nu)$，就称 $nu$ 为 $n$ 份完全可混合。把所有坐标同时平移或作可逆仿射变换，边缘与常和关系随之变换。下文通常取重心为零。
== 三组定量结论
取 $C=-C$，$S=(11/10) C$，$mu=U_C$。设 $sigma$ 为集中于 $S$、向量积分为零的任意 Borel 概率。记
$ nu_p = (mu + p sigma)/(1+p), quad L_d=2d(20/3)^d+d^2 dot 12^d. $
#T("定理 A　平面。")[取 $Q=[-1,1]^2$。若 $C=Q$ 且 $0 <= p <= 1/56$，则 $nu_p$ 对所有 $n>=3$ 完全可混合。若平面紧凸体 $K$ 包含非退化闭平行四边形 $H$，二者的面积重心相同且 $49|H| >= 48|K|$，则 $U_K$ 对所有 $n>=3$ 完全可混合。]

#T("定理 B　四维。")[若 $d=4$ 且 $0 <= p <= 1/375000$，则 $nu_p$ 对所有 $n>=5$ 完全可混合。同样的结论适用于重心为零的紧凸体 $K$ 的均匀律，只要 $C subset.eq K subset.eq S$ 且 $375000|K| <= 375001|C|$。]

#T("定理 C　奇数维。")[若 $d>=3$ 为奇数，$n=d+1$，$0 <= p <= 1/L_d$，则 $nu_p$ 完全可混合。若 $K$ 为零重心紧凸体，$C subset.eq K subset.eq S$ 且 $|K| <= (1+1/L_d)|C|$，则 $U_K$ 对该份数完全可混合。]

== 零和检验
在紧集 $S$ 上记 $T_n={ (x_1,...,x_n) in S^n: sum_i x_i=0 }$。若每个有界连续实函数 $f$ 都满足
$ (forall x in T_n, quad sum_i f(x_i) >= 0) quad ==> quad integral f dif nu >= 0, $
则存在支撑在 $T_n$ 上、坐标边缘均为 $nu$ 的概率。反向直接对零和元组积分即可。

为看充分性，令各行分别有检验函数 $w_i$。若 $sum_i w_i (x_i)>=0$ 在 $T_n$ 上成立，对坐标的所有循环移位求和，得 $f=sum_i w_i$ 满足左侧条件。因此 $sum_i integral w_i dif nu>=0$。如果函数和在 $T_n$ 上为零，对正负两种符号应用同一推理，边缘积分和也只能为零。这样在可分解函数空间上就定义了一个与表示方式无关的正线性泛函。作正延拓后用 Riesz 表示得到有限测度。仅在一行放入常数或任意连续函数，依次确定总质量为一与每一行的边缘，故所有约束同时成立。
#foot[正式声明 A1、A2、B1、B2、C1、C2。共用判据可核对 JointLaw、JointMoment 和两份 ZeroJoint 源模块。]
#pagebreak()

#section("02　/　定理 A","平面三份的关键是一个仿射下界")
设 $F$ 是在 $S=(11/10)Q$ 上通过零和检验的连续函数，记 $av$ 为 $Q$ 上的均匀期望，$m=av(F)$。对 $n=3,4,5$，证明所需的共同估计为
#note[
$ m>=0, quad exists a,b in RR, quad forall (s,z) in S, quad a s+b z <= F(s,z)+48m. $ <minor>
]
三份时，以 $(2p,2q)$ 为指定点，$|p|,|q| <= 11/20$。本节的 $p,q$ 是坐标参数。用 $U$ 表示 $[-1,1]$ 上均匀期望。令 $r=1-|p|$，定义
$ w_p (u)=1+3 |p| r^2 (1/2-|u|), quad B_p h = U_u [w_p (u) h(-p+r u)], $
$ L_p h=U_s [(1-3p s)h(s)], quad R_p=B_p-L_p. $
对两个坐标各使用一对相反的参数，得到另外两个点。它们与指定点的向量和逐点为零。权函数为偶函数，两名配对点的平均检验值相同，故 $-F(2p,2q)<=2B_p B_q F$。此处只对辅助参数取积，不要求扰动概率的坐标独立。
== 残差和交叉项
#T("第一步。")[一维换元给出 $U w_p=1$。$B_p$ 和 $L_p$ 对仿射函数的取值相同，故 $R_p$ 消去仿射项。$B_p$ 的密度以 $13/5$ 为上界。对非负连续函数 $h$，分段积分给出 $-6/5 U h <= R_p h <= 7/10 U h$。]

#T("第二步。")[固定外坐标零和三元组，三条内坐标截面为 $f,g,h$，令 $T=U f+U g+U h$。一维支撑线引理给出斜率 $ell$ 使 $f(x)+2T-U f-ell x>=0$。这个非负函数的均值是 $2T$，且 $R_p$ 在其上的取值正好是 $R_p f$。第一步便将后者夹在 $-(12/5)T$ 和 $(7/5)T$ 之间。外层再积分，$B_p R_q$ 项的上界为 $(13/5) 6(7/10)m$，转置后的 $L_q R_p$ 项以 $6 dot (527/400)m$ 为界。]

#T("第三步。")[对两组三元组的六种配对，按 $2-v sum_i s_i z_(tau(i))$ 加权，其中 $|v|<=1$。由 $sum_i |s_i|<=2$ 得权非负。取 $v=frac(400p q,121)$，得 $9p q av(s z F)<=(363/100)m$。]

展开 $B_p B_q=B_p R_q+L_q R_p+L_p L_q$，总误差系数为
$ 2(1+13/5 dot 6 dot 7/10+6 dot 527/400+363/100)=4691/100<48. $
取斜率 $a=3 av(s F)$、$b=3 av(z F)$ 即得所需下界。对正方形均匀三份的零和联合律积分可得 $m>=0$。
#foot[一维残差、支撑线与张量分解对应 Residual、PartnerDual、Fibres、CrossMoment、TensorBound、TripleDual。这里展示估计的衔接，分段积分的全部端点见公开的 Lean 源码。]
#pagebreak()

#section("03　/　定理 A","从正方形内的估计推到外层凸体")
== 四份、五份与拼接
设 $k=n-1$。四份时，给定正方形内一点，使用另外三个点的仿射估计。五份时把一个均匀点 $w$ 分成 $(w+v)/2$ 与 $(w-v)/2$，$v$ 在四个顶点上等概率选取。四个半尺度正方形拼成原正方形，两项各为均匀分布，和仍为 $w$。轮换分拆的位置，便得到在 $Q$ 上非负的函数
$ G(s,z)=F(s,z)+k m-a s-b z, quad av(G)=(k+1)m. $
对 $x in S$，用 $y mapsto -x/k +(3/5)y$ 处理其余 $k$ 个点。像在 $Q$ 内，面积换元使非负函数均值至多放大 $25/9$ 倍。取三名零和均匀伙伴或两对互反点，误差系数 $frac(25k(k+1),9)-k^2$ 在 $k=3,4$ 时均小于 48，故第 2 节的下界仍成立。

将下界对零重心 $sigma$ 积分，得 $integral F dif sigma >= -48m$，故
$ m + p integral F dif sigma >= (1-48p)m >=0 quad (0<=p<=1/56). $
对同一边缘的两份零和耦合，取乘积后拼接，可将份数相加。由 $3,4,5$ 出发，每次加三，即得所有 $n>=3$。
== 为什么面积比例已足够
#grid(columns:(1fr,41mm),gutter:4mm,
  [将 $H$ 和 $K$ 同时作仿射变换，使 $H$ 的像为 $Q$。变换后的外体仍记为 $K$。面积比不变，故 $|K|-4<=1/12$。若 $K$ 含横坐标 $t>1$ 的点，凸性迫使其与正方形右边围成的外三角形都在 $K$ 内。由三角形面积为 $t-1$，得 $t<=1+1/12<11/10$。另外三边同理，故 $K subset.eq S$。],
  box(width:41mm,height:33mm)[
    #place(top+left,dx:3mm,dy:1mm,rect(width:22mm,height:22mm,stroke:0.7pt+teal,fill:light))
    #place(top+left,dx:25mm,dy:1mm,polygon((0pt,0pt),(12mm,8.5mm),(0pt,22mm),fill:rgb("f3dfba"),stroke:0.7pt+rgb("926020")))
    #place(top+left,dx:25mm,dy:9.5mm,line(length:12mm,stroke:(paint:ink,thickness:0.55pt,dash:"dashed")))
    #place(top+left,dx:36.3mm,dy:8.8mm,circle(radius:0.7mm,fill:ink))
    #place(top+left,dx:11.6mm,dy:9.3mm,[$Q$])
    #place(top+left,dx:25mm,dy:11mm,text(size:9pt)[$t-1$])
    #place(top+left,dx:0mm,dy:25mm,box(width:41mm)[#align(center)[#small[截面示意，横向放大]]])
  ])

令 $R(s,z)=F(s,z)+48m-a s-b z$。利用 $R>=0$、$Q subset.eq K$ 与两个重心为零，
$ integral_K F dif x +48m |K| = integral_K R dif x >= integral_Q R dif x =49m |Q|. $
右端至少为 $48m|K|$，故 $U_K$ 通过检验。将各行同时推回即可。
#note[#lead[两条阈值的区别]　外壳与内核的面积比可达 $1/48$，超过第一结论给出的 $1/56$。故直接用扰动界不足以得到面积结论。积分非负仿射余量也覆盖外壳面积为零的情形。]
#foot[声明 ParaShell.squareMixture、ParaShell.parallelogramCore。仿射对应与截面估计见 AffineMix、AffineArea、SideArea、ShellBody。]
#pagebreak()

#section("04　/　定理 B 与 C","高维扰动的共同证明")
下面设 $C=-C$，$S=(11/10)C$。令 $f$ 通过 $n$ 行零和检验，$U=integral f dif U_C$。用已有的对称体均匀律常和定理 FinanceSharp.all_counts，可知 $U>=0$。本节四维时先取 $5<=n<=9$，奇数维时只取 $n=d+1$。
== 缩放平移
取 $k=n-1$ 并定义
$ T_x (u)=u/2-x/k, quad g(x)=integral_C f(T_x (u)) dif U_C (u). $
当 $x=(11/10)z$、$z in C$ 时，$T_x (u)$ 是 $u$ 与 $-(11/(5k))z$ 的中点。由 $k>=3$ 以及内核的对称性和凸性，像仍在 $C$ 内。缩放一半再平移，推前测度以 $2^d U_C$ 为上界。这个支配只用于非负被积函数。

取 $k$ 个边缘为 $U_C$ 且和为零的随机点 $u_j$。将 $x$ 与各 $T_x (u_j)$ 放在同一元组，积分得到 $f(x)+k g(x)>=0$。另取 $n$ 个零和噪声坐标，对任一零和元组逐行变换并积分，知 $g$ 也通过 $n$ 行零和检验。连续性来自有界控制收敛。
== 从中点到任意居中概率
若已有 $g(x)+g(-x)<=B U$，则 $g(0)<=frac(B U,2)$。令 $z=(x+y)/2$，把 $(-x,-y,z,z,0,...,0)$ 代入 $g$ 的检验，得
$ g(x)+g(y)<=2g(z)+D, quad D=(2B+(n-4)B/2)U. $
定义弦上的误差 $e(t)=(1-t)g(x)+t g(y)-g((1-t)x+t y)$。若最大值在前半段取得，则 $2e(t)<=e(2t)+D$，后半段用 $2t-1$ 替代。故最大值不超过 $D$。

在 $RR^(d+1)$ 中考察图像点 $(x,g(x))$。Carathéodory 定理允许用至多 $d+2$ 个点表示凸包中的一点。逐次加入一个顶点，上述弦误差至多累加 $d+2$ 次。由闭性，估计对闭凸包也成立。零重心条件将图像平均的第一坐标固定为零，因而
#note[
$ integral g dif sigma <= g(0)+(d+2) D, quad integral f dif sigma >= -k (g(0)+(d+2) D). $
]
这个步骤直接作用于概率测度，允许原子和非对称扰动。
#foot[对称体输入见 FinanceDirections 与 FinanceSharp.all_counts。平移、检验和凸包步骤见 ShiftedCore、SmoothedTests、CoreHull。]
#pagebreak()

#section("05　/　定理 B 与 C","两种反射估计与精确阈值")
== 四维的有限窗口
对 $n=5,...,9$，固定两行 $y,-y$，另 $n-2$ 行使用内核的均匀零和耦合。积分可得 $f(y)+f(-y)+(n-2)U>=0$。因此 $G(y)=f(y)+f(-y)+7U$ 在 $C$ 上非负。将第 4 节的推前支配用于 $G$，再利用 $T_(-x) (-u)=-T_x (u)$，可得
$ g(x)+g(-x)+7U <=16 integral G dif U_C =144U. $
故可取 $B=144$，$g(0)<=72U$，$D<=648U$。于是
$ integral g dif sigma <=(72+6 dot 648)U=3960U, quad integral f dif sigma >= -375000U, $
后一个估计使用 $k<=8$ 并放宽到原稿常数。令 $L=375000$，对 $0<=p<=1/L$，
$ U+p integral f dif sigma = (1-p L)U+p(integral f dif sigma + L U)>=0. $
归一化即可由检验得到所需联合律。由五至九份拼接，每次加五，覆盖所有 $n>=5$。
== 奇数维为什么只处理临界份数
当 $d$ 为奇数时，$n=d+1$ 为偶数，可用相反对填满。重复 $y,-y$ 得 $f(y)+f(-y)>=0$。取 $A=2^d U$，则 $g(x)+g(-x)<=2A$，$g(0)<=A$。第 4 节的中点误差为 $(d+1)A$。积分后所需系数满足
$ d dot 2^d (1+(d+2)(d+1)) <= d dot 2^d (d+2)^2 <= d dot 8^d <= d^2 dot 12^d <= L_d. $
这里 $d+2<=2^d$ 对 $d>=3$ 成立。对混合律使用本页第一段的非负分解，将 $L$ 改为 $L_d$ 即得所需结论。这个论证只取临界份数 $d+1$。
== 由扰动律恢复外体的均匀律
置 $E=K without C$。若 $|E|=0$，两种均匀律相同。否则由 $K,C$ 的零重心可知 $integral_E x dif x=0$。取 $sigma=U_E$ 和 $p=frac(|E|,|C|)$，则
$ U_K=(U_C+p U_E)/(1+p). $
夹层假设控制支撑，体积界控制 $p$。外层本身无需凸，也无需对称。整个推导没有除以 $1-p L$，因而保留端点。
#foot[四维用 Reserve4，奇数维用 OddCritical。两个包中的 Mixture 与 VolumeCorollary 分开构建。]
#pagebreak()

#section("06　/　平面双约束","对称化区域上的零和与恒定规范和")
#T("定理 D。")[设 $D subset.eq RR^2$ 紧且凸，原点在其内部。令
$ p(x)=inf { t>0 : x in t D }, quad C={x:p(x)+p(-x)<=2}. $
存在一份三元联合概率，使三行的边缘都为 $U_C$，且在同一概率下几乎必然有
$ x+y+z=0, quad p(x)+p(y)+p(z)=2. $
]
本节 $p$ 表示 Minkowski 泛函。它可以不是偶函数。由有界性与原点的内点条件，$p$ 连续且控制欧氏范数，$C$ 为包含零点邻域的对称紧凸体。这里使用 $C$ 的面积律，所测量的三个规范值来自原来的 $D$。
== 有限个支撑形式的情形
先设 $p$ 是有限个线性形式的最大值。不同形式相等的点构成零测集。对几乎每个 $x in C$，设唯一取到最大值的形式为 $a$，并有 $x!=0$ 和 $p(x)+p(-x)<2$。给定 $0<t<2$，置 $L_a (v)=p(v)-a(v)$，在
$ z=-x-y, quad L_a (y)<=t, quad L_a (z)<=2-t $
的约束下最大化 $det(x,y)$。可行集闭，且由 $L_a (y)+L_a (z)=p(x)+p(y)+p(z)$ 得到有界性。点 $y=-t x/2$ 同时严格满足两约束，沿垂直于 $x$ 的正向略移即得正行列式。

若某一约束有余量，沿 $x$ 或 $-x$ 略移可使两约束同时严格，因为对 $a$ 以外的每个形式 $b$ 都有 $(b-a)x<0$。这一移动保持行列式。再沿正向垂直移动便与最大性矛盾，故两约束均取等号。
== 非退化与唯一性
在 $y,z$ 选取达到最大值的形式 $b,c$，置 $u=b-a$、$v=c-a$、$E w=(u w,v w)$，并写 $alpha=-u x$、$beta=-v x$。由于两段长度严格为正，$b$ 和 $c$ 都不同于 $a$。由 $a$ 在 $x$ 唯一且 $p(x)+p(-x)<2$，有 $0 < alpha < 2$ 及 $0 < beta < 2$。此时 $E x=(-alpha,-beta)$，$E y=(t,t-2+beta)$。直接展开，
$ 2 det(E x,E y)=t beta (2-alpha)+(2-t)alpha(2-beta)>0. $
故 $E$ 保向可逆。对另一解 $y'$，有 $u y'<=u y$ 和 $v y'>=v y$。由 $alpha,beta>0$，
$ det(E x, E y') = beta u y' - alpha v y' <= beta u y - alpha v y = det(E x,E y). $
交换两解可得相等。由 $alpha$ 和 $beta$ 均严格为正，等号迫使 $E y'=E y$。由可逆性得 $y'=y$。
#foot[支撑形式、定向截面和比较引理分别见 PlaneFaces、PlaneSection、PlaneFrame。]
#pagebreak()

#section("07　/　平面双约束","保体积轮换与一般凸体的极限")
== 一份联合律同时满足两种约束
设 $x,y,z$ 各自的最大形式为 $a,b,c$。在坐标 $(U,V,t)=(u x,v x,t)$ 中，将第一行由 $x$ 换为 $y$ 对应于仿射变换
#note[
$ (U,V,t) mapsto (t,t-2-V,2+U). $
]
线性部分的行列式绝对值为一。平移和线性坐标共轭保持这一性质。对每种非退化标签，上式都定义在整个参数空间中。

按唯一最大形式的三元标签分块，取满足截面条件和行列式为正的区域。分块可测，且由唯一性互不相交。要在尚未确定 $y,z$ 的分布时排除并列最大值，可以先取所有标签仿射变换及其两次复合，对第一行的例外零测集取原像。有限并仍为零测集。去掉这些原像以及第一行的边界和零点，便能同时保证三行都具有唯一最大形式。这里没有预先使用第二、第三行均匀的结论。

轮换将标签 $(a,b,c)$ 的区域双射到 $(b,c,a)$ 的区域，三次轮换返回原参数。于是得到保持 $C times (0,2)$ 上限制体积的映射 $T$。若 $w$ 在此参数域上均匀，取
$ (pr_1 w, pr_1 T w, pr_1 T^2 w), quad pr_1 (x,t)=x. $
第一行边缘由乘积公式给出，其余两行由保体积性得到。第 6 节的两个截面等式保证向量和与规范和同时满足要求。
== 逼近任意规范
令 $r_j=1-1/(2(j+1))$。对单位圆上的每一点作从下方接触 $p$ 的支撑线性形式。由 Hahn-Banach 延拓与紧性，取有限多个形式并加入零形式，得到最大值 $q_j$ 满足 $p/2<=r_j p<=q_j<=p$。区域 $C_j={x:q_j (x)+q_j (-x)<=2}$ 均包含 $C$，也都落在共同紧集 $p<=4$ 内。示性函数逐点收敛，支配收敛给出归一化面积积分的收敛。

取三行任意有界连续检验函数，在 $q_j$ 对应的双约束集上最小化三项之和。已构造的联合律保证最小值不高于三个边缘积分之和。极小点列可取收敛子列。夹逼保证极限点满足原来的两条等式。对任意有限组矩，若不能同时实现，分离得到的线性组合便与这个极小值不等式矛盾。最后由紧性得到一份实现全部矩条件的联合概率。
#foot[正式声明为 GaugePlane.main。换元和取极限可查 PlaneVolume、PlaneOrbit、PlaneCover、PolygonLaw、PolyApprox、AreaLimit、PerimeterLimit。]
#pagebreak()

#section("08　/　平面推广","任意中心对称平面内核的四条结论")
正方形的证明利用了两个独立的坐标方向。若内核只有中心对称性，可以改用规范截面与凸包接触点来构造配对。这个方法还给出一个仅用反射交面积的判据。
== 定理 E
以下各条对每个整数 $n>=3$ 成立。前三条设 $C=-C$ 为有内点的平面紧凸体，$mu=U_C$。所有重心均取在原点。每个结论都要求同一个联合概率同时实现所有指定边缘，且向量和几乎必然为零。
#note[
  #lead[E1　任意居中扰动]　设 $1<=a<2$，$sigma$ 是支撑在 $a C$ 内的零重心 Borel 概率。当
  $ 0<=p<=frac(25(1-a/2)^2,3026), $
  边缘 $nu_p=(mu+p sigma)/(1+p)$ 完全可混合。允许 $sigma$ 带原子或不对称。
]
#T("E2　测度支配。")[若零重心概率 $nu$ 集中在 $C$ 内，且对每个 Borel 集 $A$ 都有 $nu(A)>=(12104/12129)mu(A)$，则 $nu$ 完全可混合。]

#T("E3　可测外层。")[若 $K$ 是有界的 Lebesgue 可测集，重心为零且 $C subset.eq K subset.eq (1001/1000) C$，则 $U_K$ 完全可混合。这里在 Borel 事件上取均匀律，$K$ 本身可以不是凸集或闭集。]

#T("E4　反射交面积。")[设 $K$ 为有内点的平面紧凸体，重心为零。只需
$ |K inter (-K)| >= 556/557 |K|, $
便有 $U_K$ 完全可混合。所需的夹层包含关系由面积界推得。]
== 与定理 A 的关系
E1 对每个中心对称平面内核都适用。若令 $a=11/10$，其通用上限为 $81/48416$，正方形的专门估计仍能给到 $1/56$。E3 与 E4 使用不同的几何信息。前者允许不规则外层，后者只需一个凸体与其自身反射的交面积。
#foot[四项主声明分别为 PlanarReserve.planarMixture、dominatedLaw、measurableSandwich 与 reflectionArea。E3、E4 的可逆仿射像另有同版辅助核验。]
#pagebreak()

#section("09　/　定理 E 的证明","从半尺度积分到三份耦合")
令 $s=1-a/2>0$，$b=s^(-2)$，$L=(3026/25)b$。沿用第 1 节在 $a C$ 上的零和检验，取 $U=integral f dif mu$。对 $n=3,4,5$，只要得到 $integral f dif sigma >=-L U$ 即可。
== 一项半尺度估计
三份时先证明 $integral f(x/2) dif mu(x)<=8U$。若 $C$ 是多边形且 $q$ 是它的规范，在平面与一个高度坐标的乘积中取
$ D=(C times (0,1]) without ((C/2) times (0,1/2]), $
$ B={ (x,r): 1/2<r<=1, quad q(x)<r }. $
切片积分得 $|B|=frac(7|C|,24)$，$|D|=3|B|$。对几乎每个 $(x,r) in B$，在 $q(y)<=r$ 和 $q(z)<=r$、$z=-x-y$ 下最大化 $det(x,y)$。若一项不取等，先沿 $x$ 的方向调整再作横向微移，可使行列式变大。故 $q(y)=q(z)=r$。

以 $alpha,beta$ 表示在 $y,z$ 取等的支撑形式。分片映射将 $(x,r)$ 分别送到 $(y,r+alpha x)$ 和 $(z,-beta x)$。两者的绝对行列式均为一。截面上的有向面积比较保证每个分片的像不重叠，支撑形式并列的例外由保体积换元排除。两类像连同 $B$ 在零测集之外覆盖 $D$。对三元组检验求积分，得
$ 0 <= integral_D f(x) dif (x,r) = |C| (U-1/8 integral f(x/2) dif mu(x)). $
一般内核由外接对称多边形逼近。先以 $f(t thin dot)$ 在固定 $t<1$ 时取极限，再令 $t$ 从下方趋于一，保证检验始终在原域内。
== 将误差局限在内核
置 $R(x)=f(x)+2f(-x/2)$，则在 $C$ 上 $R>=0$ 且 $integral R dif mu <=17U$。若 $y+t C subset.eq C$ 且 $t>0$，面积变换给
$ integral R(y+t u) dif mu(u) <=17t^(-2)U. $
令 $r=frac(5s,4)$，$H(y)=integral f(y+r u) dif mu(u)$。对 $x in a C$，记
$ B_x=integral f(-x/2+s u) dif mu(u), quad D_x=integral f(x/4-frac(s u,2)) dif mu(u). $
取一对反向均匀噪声，得 $f(x)+2B_x>=0$。上面的支配给出 $B_x+2D_x<=17b U$。若 $y+z=-x/4$ 且两点的 $r C$ 平移都在内核中，三行相关噪声给 $D_x +H(y)+H(z)>=0$。消去 $B_x$ 与 $D_x$ 得
$ f(x)+34b U+4(H(y)+H(z))>=0. $
#foot[多边形分块与极限见 RimLayer、RimAssembly、RimLimit。噪声尺度为 $-s/2,r,r$，三个单位方向的第一坐标为 $1,1/5,1/5$，另两个坐标相消。具体构造见 NoiseTriangle 与 RimCharge。]
#pagebreak()

#section("10　/　定理 E 的证明","接触点、外层体与反射面积")
== 从有限个接触点回到任意扰动
取 $a C$ 上截距最大的仿射下界 $m+ell(x)<=f(x)$。若接触点凸包不含零，分离后可改善截距。于是至多三个接触点 $v_i$ 及非负权 $w_i$ 满足 $sum w_i=1$、$sum w_i v_i=0$。必要时补入零权重方向，使这些向量张成平面。

令 $Z=sum_i [-v_i/8,v_i/8]$。由 $frac(3a,8)+r<=1$，有 $Z+r C subset.eq C$。将立方体沿负权重方向推到最先遇到的面，得到 $Z$ 的分块。各正权重面的投影内部不交，第 $i$ 块在 $y mapsto -v_i/4-y$ 下保持面积。把上一节末式用于接触点及反射点对，分块积分使线性项抵消，得
$ m+34b U+8 integral H dif U_Z >= 0. $
对 $Z$ 与 $C$ 各取三份均匀零和耦合。两者独立相加并缩放，得双重平均下 $f(-(y+r u)/2)$ 的积分非负。故由 $R$ 的估计得 $integral H dif U_Z<=17r^(-2)U$。代回即得 $m>=-L U$，因为 $34b+136r^(-2)=L$。对原扰动积分即可消去 $ell$。
== 四份、五份与几何推论
当 $n in {4,5}$ 时，取 $k=n-1$、$t=frac(4s,3)$，令 $g(x)=integral f(-x/k+t u) dif mu(u)$。由 $a/k+t<=1$ 和第 4 节的反射与弦方法，取 $A=(5/2)t^(-2)U$，可得 $integral g dif sigma<=21A$。所需系数 $210t^(-2)=(945/8)b<=L$。与三份一起拼接给出 E1。

对支撑于 $a C$ 的零重心概率 $nu$，若 $mu<=(1+p)nu$ 且 $p>0$，则余测度 $((1+p)nu-mu)/p$ 是居中概率。E2 取 $a=1$、$p=25/12104$。E3 取 $a=1001/1000$、$p=2001/10^6$，面积比保证测度支配。

对 E4 取 $C=K inter (-K)$，则 $|K without C|<=frac(|C|,556)$。若某个 $x in K$ 有 $z=15x/16 in.not C$，对 $u in C/16$，两点 $z plus.minus u$ 属于 $K$ 且至少一点不在 $C$。两次换元给 $|C|<=512|K without C|$，矛盾。故 $K subset.eq (16/15)C$，取 $a=16/15$、$p=1/556$ 即得 E4。对可逆仿射像，坐标和相应变为 $n$ 倍的像重心。
#foot[接触点与分块见 Contacts、ContactFan、FanTiles。结论对应 ThreeRows、FourFive、DominatedLaw、MeasurableSandwich、ReflectionArea 及 AffineImages。]
#pagebreak()

#set text(size:10.8pt)
#set par(leading:0.64em,spacing:0.88em)
#section("11　/　版本与归属","十一条声明的可核查记录")
五件证明包分别完成了空目录重编、精确声明比对、传递公理核查以及非作者的语义审查。各包中的证明模块按独立构建路径计数，重复使用的模块不另计数学贡献。
#v(1mm)
#table(columns:(0.64fr,3.05fr,0.78fr,1.22fr), align:left+horizon, inset:(x:5pt,y:5.5pt),
  stroke:(x,y)=>(bottom:0.45pt+hair),fill:(x,y)=>if y==0 {light} else {none},
  [#tag[编号]],[#tag[Lean 命名空间及正式声明]],[#tag[模块]],[#tag[包摘要前缀]],
  [A1-2],[#small[ParaShell.squareMixture \ ParaShell.parallelogramCore]],[41],[#small[acb2a5c5ef85]],
  [B1-2],[#small[Reserve4.symmetricCoreMixture \ Reserve4.fourDimensionalVolume]],[9],[#small[058234f7df43]],
  [C1-2],[#small[OddCritical.oddCriticalMixture \ OddCritical.oddCriticalVolume]],[11],[#small[11facbda8371]],
  [D],[#small[GaugePlane.main]],[15],[#small[c81fe4768678]],
  [E1-4],[#small[PlanarReserve.planarMixture \ PlanarReserve.dominatedLaw \ PlanarReserve.measurableSandwich \ PlanarReserve.reflectionArea]],[35],[#small[6b53ea1e40a8]],
)
#src[#link("https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/tree/c78a11b3a7e0f7b791958259a5fac28674249b93/formalization/src")[公开的 Lean 4 源码及对应定义]。五组共 127 条重放命令，均正常结束。]
== 结果与前作
Wang 在综述的第 5 个公开问题中提出一般凸体的完全混合问题。Boulden 的平面稿已有中心对称体和邻近平行四边形的结果，另一稿的定理 A 讨论高维中心对称体，其 $d>=5$ 部分另列所需前提。本文直接调用已核验的对称体模块，没有把该前提作为公理。

定理 B、C 共同使用原项目 FinanceDirections 和 FinanceSharp 的对称体定理。定理 A 采用正方形伙伴分布与仿射下界。定理 D 用平面截面分块与紧集矩方法。定理 E 结合平面分块与高维估计。本文五组结论来自已有研究，本文统一记号和证明组织，不主张首次发现、参数最优或一般问题已经解决。
== 文献与原始材料
#block(inset:(left:0pt))[
  #text(size:10.5pt)[
  #lead[1]　R. Wang. #emph[Current open questions in complete mixability]. Probability Surveys 12 (2015), 1-20，见第 14 页。#link("https://doi.org/10.1214/14-PS250")[DOI 10.1214/14-PS250]。

  #lead[2]　T. Boulden. #emph[Complete Mixability of Centrally Symmetric Planar Convex Bodies]. 定理 1.1、1.5。#link("https://doi.org/10.5281/zenodo.25027076")[Zenodo 25027076]。

  #lead[3]　T. Boulden. #emph[Complete Mixability of Uniform Distributions on Centrally Symmetric Convex Bodies]. 定理 A 及推论 1.1。#link("https://doi.org/10.5281/zenodo.25053084")[Zenodo 25053084]。

  #lead[4]　Liuning Peng，研究手稿（2026 年 12 月 27 日），PARALLELOGRAM.md、HIGH_RESERVE.md 第 4、5 节、GAUGE_PERIMETER.md 首项定理及 UNIFORM_RESERVE.md 第 4、5 节。原手证与阈值保留原归属。
  ]
]
#foot[证明设计、Lean 编写与本文整合有 OpenAI Codex 参与。独立核验由不同 Codex 会话承担。这份综合稿尚未经过同行评审。]
