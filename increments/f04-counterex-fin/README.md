# F04 · 反例优先与有限证书：三组目标的实测诊断与纯 Mathlib 形式化障碍证书

> 作者：Liuning Peng（辅助工具：Antigravity） · 核验环境：台式机 VM-203，Lean 4.33.1，Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`
> 诚实口径说明：本目录包含 **作者本地/远端机器核验** 的三个纯 Mathlib 形式化证书（零 `sorry`、零 `native_decide`、仅依赖 `[propext, Classical.choice, Quot.sound]`）以及可复现 C++/Python/SAT 搜索与尺度基准。**三组原题（Toeplitz 永久式 2 题、14×14 无轴平行正方形网格 1 题、F02 平移素数 EKG 5 题）均未达到整题完结，未向 `lefttosolve2/open-math-agents` 提交整题 PR 或领取 lease。**

---

## 一、三组目标的实测结论总览

| 目标 | 题目编号 | 当前平台状态（2026-12-30 复核） | 实测与数学诊断结论 | 本轮已核验 Lean 4.33.1 产出 |
|---|---|---|---|---|
| 1. Toeplitz 永久式 | `oeis-a369831`, `oeis-a369833` | 均 Open，无待审整题 PR（`A369831.R1` 已合入 `H1`、`H2` 未解；`A369833.R1` 两步未解） | 反例路线与泛化证明路线均受阻：见第二节 | `ToeplitzMidSwapNonMonotone.lean` |
| 2. 14×14 无轴平行正方形网格 | `maximum-axis-parallel-square-free-grid-subsets` | Open，无证明 PR；原题断言上界 `S.card ≤ 112` | 113 点反例经多路强搜索未现；上界 SAT/B&B/LP 在 $n=9\text{--}10$ 爆炸：见第三节 | `Grid14Witnesses.lean` |
| 3. F02 平移素数 EKG | `oeis-a257311`–`oeis-a257315` | 均 Open；5 题条件归约已于 `3c7a8a6c` 完成对齐（不重做） | 轨线实测小奇素因子高频出现，但 `F02.Criterion` 隐含 Linnik 指数 $L=2$ 障碍：见第四节 | `CriterionBarrier.lean` |

---

## 二、目标 1：Toeplitz 永久式（`oeis-a369831`, `oeis-a369833`）

1. **已核范围扩展（新算例）**：
   - `A369831`（标签 $1\dots n$）：前人（`@EugeneDraitsev`）已穷举至 $n=13$（$13!=6{,}227{,}020{,}800$ 个排列），$5 \le n \le 13$ 均无碰撞。
   - `A369833`（前 $n$ 个素数）：OEIS 仅算至 $n=9$，前人（`@i-kacba`）穷举至 $n=10$。本轮在 VM-203 用中心固定 + 反转折叠 Glynn 公式（模 $2^{54}$ 筛重 + 128 位精确复核，并与独立 Python Ryser 精确计算逐比特核对一致 `per(2..31) = 2597094620811897948`）**穷举了全部 $11!=39{,}916{,}800$ 个排列（63.15s）**，结果 `mod54_hits = 0, exact_hits = 0`，即 $A369833(11) = 11! = 39{,}916{,}800$，未发现反例。
2. **为什么高阶随机搜索几乎不可能撞到反例（变分生日悖论计算）**：
   - 实测 $n=4\dots 9$ 全部排列的局部密度期望碰撞数：
     - `A369831`：$n=4: 0.2462$（实撞 1 对），$n=5: 0.1467$，$n=6: 0.1014$，$n=7: 0.0663$，$n=8: 0.0466$，$n=9: 0.0338$，步进衰减比约 $0.73 \approx 2/e$。
     - `A369833`：$n=4: 2.94\times 10^{-2}$，$n=9: 2.13\times 10^{-5}$，因素数增长多出 $(\ln n)^n$ 因子，衰减更快（$n=11$ 仅约 $10^{-6}$，$n=12$ 仅约 $2\times 10^{-7}$）。
   - 即使在最优倾斜分布（按对角线出现频次倾斜排列分布，变分最大化 $G(\rho) = -1 - 2 D_{\mathrm{KL}}(\rho\|\mathrm{Unif}) - \Phi(\bar{u})$）下，$G_{\max} = -0.2846 < 0$（$e^{G_{\max}} \approx 0.7523 < 1$）。因此大 $n$ 的随机碰撞期望指数衰减，且已知 $n=4$ 碰撞 `[1,3,4,2]` vs `[4,2,3,1]`（永久式 `1265`）在等差平移 $+1$ 后即破裂（`diff = 12`），属于孤立数值巧合而非代数恒等式。
   - 在 `A369831`（$n=14,15$）与 `A369833`（$n=12,13$）上运行配对模拟退火（`sa_hunter.cpp`，在 $n=4$ 秒出已知反例），在高阶仅压至相对差 $2.3\times 10^{-5}\text{--}3.6\times 10^{-4}$，未找到零差碰撞。
3. **为什么直接单调性证明也行不通（已 Lean 形式化）**：
   - 当 $n$ 为偶数时，主对角线（距离 $0$）与中点带（距离 $n/2$）在对称 Toeplitz 矩阵中均恰好出现 $n$ 次。
   - 本轮在 [ToeplitzMidSwapNonMonotone.lean](lean/ToeplitzMidSwapNonMonotone.lean) 中针对原题定义 `OMA.S_oeis_a369831.toeplitz` 与 `OMA.S_oeis_a369833.toeplitz` 用纯内核 `decide +kernel`（零 `native_decide`）证明：在 $n=6$ 时，交换距离 $0$ 与距离 $3$（满足 $\sigma(0) < \sigma(3)$）的永久式差值**可正可负**：
     - `A369831`：`[1,2,3,4,5,6] → [4,2,3,1,5,6]` 增（`449652 < 476340`）；`[1,3,5,4,2,6] → [4,3,5,1,2,6]` 减（`1066493 > 1064441`）。
     - `A369833`：`[2,3,5,7,11,13] → [7,3,5,2,11,13]` 增（`14998965 < 16847145`）；`[2,5,11,3,7,13] → [3,5,11,2,7,13]` 减（`45498589 > 45449085`）。

---

## 三、目标 2：14×14 无轴平行正方形网格（`maximum-axis-parallel-square-free-grid-subsets`）

1. **上界不可满足证书（`a(14) ≤ 112`）的尺度实测**：
   - 在 VM-203 `/nas` 从源码编译 **CaDiCaL 3.1.1** 与 **Kissat 4.0.5**，对 Totalizer 编码（含基础版与四奇偶类分组 + $D_4$ 对称破缺版）做实测：
     - $n=7$（$|S|\ge 33$ UNSAT）：CaDiCaL `0.073s` / Kissat `0.105s`
     - $n=8$（$|S|\ge 42$ UNSAT）：CaDiCaL `0.293s` / Kissat `0.233s`
     - $n=9$（$|S|\ge 52$ UNSAT）：Kissat `17.039s` / CaDiCaL `25.886s`（仅 +1 阶耗时暴涨 ~75 倍）
   - 独立 C++ 不交正方形打包分支定界（`bnb_bench.cpp`）：$n=7$ `0.020s`（2.8 万节点），$n=8$ `0.555s`（59.5 万节点），$n=9$ 15 秒超时（>1378 万节点）。
   - 线性规划对偶上界（`lp_subgrid.cpp`，引入全部 1,841 个步长 $s\ge 1$ 的 $k\times k$ 子网格不等式 $k=2\dots 13$，含四个已知 $a(13)=98$ 的 $13\times 13$ 子网格）：
     - 仅 819 个基本正方形（$k=2$）：LP 上界 `147.01`
     - $k \le 7$：LP 上界 `129.75`
     - 全部 $k \le 13$：LP 上界 `123.58`（仍高于 112 整整 11.58 个点；矩形条带 $a(2,14)=21, a(3,14)=30, a(4,14)=38, a(5,14)=46$ 密度均 $\ge 0.657$，更宽松）。
   - 结合 Simon Felix（2019）用 32 核 Gurobi 跑 141 天才证出 $a(13)=98$ 的历史记录，以及 Left to Solve 禁止 `native_decide`（仅允许 Lean 内核归约），纯 SAT/DRAT/LRAT 路线在单机和 Lean 内核规模下均不可行。
2. **113 点反例的校准多路强搜索**：
   - 先校准可变基数单翻转 Breakout Local Search（`bls_flex_v2.cpp`）和 16 副本并行回火（`pt_sa.cpp`）：
     - `BLS2` 从纯随机出发 **13.20s 命中 $a(12)=85$**，**8.87s 命中 $a(13)=98$**；`PT-SA` **6.55s 命中 $a(13)=98$**。
   - 随后对 $14\times 14$（目标 $|S|=113$）投入 6 路互补搜索：
     1. `hunt113`（固定基数 113 的 1-1 交换 BLS，60s，523 万步）：最佳违约 `1`，回收 123 个 $D_4$ 类 112 解。
     2. `hunt_diagsym`（对角对称 105 变量 BLS，30s，1285 次重启）：0.06s 命中对角对称 112 解，113 最佳违约 `1`。
     3. `bls_flex`（75s，5024 次重启，9484 万次翻转）：**从零独立重现全部三个已知孤岛**（Karpov 族、@ddanila A、@ddanila B），427 个 $D_4$ 类 112 解，无 113。
     4. `bls_flex_v2`（300s，10,154 次重启，**4.39 亿次翻转**）：最佳 112，无 113，无第 4 孤岛。
     5. `pt_sa`（300s，205 万轮并行回火 = **131 亿次单点试探**）：最佳 112，无 113，无第 4 孤岛。
     6. 三套 **Kissat 4.0.5 精确大邻域搜索（SAT-LNS，每次放开 95–122 格精确求解）**：
        - `iter_sat_lns`（131 轮，115 次精确 UNSAT）
        - `karpov_compress_lns`（Karpov 15×15 与 16×16 最密压缩盘面，120 轮全部精确 UNSAT）
        - `crossover_sat`（Karpov/A/B 三岛跨 $D_4$ 空间交叉 + 奇偶类交叉，299 轮，198 次精确 UNSAT + 101 次局部矛盾）
   - 结论：所有强搜索均收束于 Karpov / A / B 三个已知 112 孤岛，高度支持 $a(14) = 112$，但无全局上界证明。
   - 本轮在 [Grid14Witnesses.lean](lean/Grid14Witnesses.lean) 中用纯内核 `decide` 对原题谓词 `OMA.S_maximum_axis_parallel_square_free_grid_subsets.HasSquare` 核验了上述三个孤岛的 112 点无正方形下界证书（保留 Peter Karpov 与 `@ddanila` 归属）。

---

## 四、目标 3：F02 平移素数 EKG（`oeis-a257311`–`oeis-a257315`）收口诊断

1. **前置确认**：经查 `Magicalliuning/math-research-supplements` 提交 `3c7a8a6c8929745cb3b053073316dc55e65c02e5` 及 `F02-平移素数EKG/收尾交接.md`，全部 5 个偏移（含 `A257313` 的 `Offset8` 与 `A257314` 私有引理别名副本 `Offset16`）已在前序交接中完成原题 `type_of%` 类型对齐与公理核验，本轮严格未重复或覆盖。
2. **高速轨线诊断（`diag_ekg.cpp`，5 个偏移全部跑至 $N \approx 8\text{--}9$ 万项，值域 $4\times 10^7$）**：
   - 全部五个偏移 $c \in \{2, 4, 8, 16, 32\}$ 行为高度一致：素因子 `3` 覆盖 **>54%** 的项（最大间隔仅 16–22 步），素因子 `5` 覆盖 ~27%（最大间隔 35–40 步），连续全部素因子 $>31$ 的最长游程仅 5–7 步。
   - 对 `F02.Clear c B p X` 做遍历实测（$B \in \{3,5,7,11\}, X \le 6000$）：**满足 `Clear` 的素数个数恒为 0**。
3. **为什么仍无法直接推进整题（已 Lean 形式化障碍定理）**：
   - 本轮在 [CriterionBarrier.lean](lean/CriterionBarrier.lean) 中直接引用 `F02.Escape`（commit `3c7a8a6c`），在 Lean 4.33.1 纯 Mathlib 中证明了两个无条件障碍定理（零 `sorry`、零警告、仅标准三公理）：
     - `F02.Barrier.criterion_implies_linnik2`：若 `F02.Criterion c` 成立，则存在 $P$ 使对任意大的 $M$ 存在 $X \ge M$，令**每一个**素数 $p \in (P, X]$ 都存在 $r \le X$ 使 $p r - c$ 为素数。
     - `F02.Barrier.criterion_implies_dyadic_subquadratic`：推论——对任意大的 $X$，区间 $(\max(P, X/2), X]$ 中的**每一个**素数 $p$ 都必须存在素数 $q = p r - c < 2 p^2$。
   - 原因直白：只要某素数 $p \le X$ 在 $r \le X$ 范围内没有使 $p r - c$ 为素数的乘数，`Clear c B p X` 就空真成立，同时 `Forced c X p` 集合为空、单射也空真成立，从而自动触发 `Obstruction c B X p`。
   - 这等价于要求对整个二进区间 $(X/2, X]$ 上**无一例外**地成立 **Linnik 指数 $L = 2$**（比无条件 Xylouris 的 $L=5$ 强得多，甚至比广义黎曼猜想 GRH 给出的 $O(p^2 \log^2 p)$ 还强）；并且把 `Cut` 的阈值 $p X$ 改成 $p X^k$ 只是把 $X$ 重命名为 $X' = X^k$，障碍本身具有尺度不变性。因此 F02 在当前框架下属于真正的解析数论硬障碍，无短期纯 Mathlib 整题通道。
