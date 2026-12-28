# Lean 4.33.1 证明索引与信任范围

## 从哪里读

[Wave456.lean](lean/Wave456.lean) 中的 `Wave.all_three` 是主结论。令 $p\in\{4,5,6\}$，$t\ge0$。规范谱是九阶对角矩阵，前 $p$ 个对角元为 $(1+t)/(9+pt)$，其余为 $1/(9+pt)$。定理对每条射线同时给出迹一、半正定、绝对 PPT 当且仅当 $t\le r_p$，以及绝对可分当且仅当 $t\le r_p$。秩五定理以唯一正根量化，未把根区间的小数代入结论。

[Orbit.lean](lean/Orbit.lean) 的 `Wave.Absolutely` 量化所有满足 $U^*U=I$ 的九阶复矩阵。[BaseZ2.lean](lean/BaseZ2.lean) 的 `Zeta2.PPT` 同时要求原矩阵和第一因子偏转置半正定，`Zeta2.Sep` 是由半正定乘积、加法和非负实倍数生成的锥。`Wave.same_orbit`、`abs_ppt_iff`、`abs_sep_iff` 将规范谱的整个酉轨道与所有同秩正交投影的未归一化矩阵 $I+tP$ 联系起来。

## 结论和计算依赖

下表省去共同的 Lean 标准公理 `propext`、`Classical.choice`、`Quot.sound`。数字仅指额外的 `_native.decide.ax_1_1` 计算公理数量。

| 入口 | 定理内容 | 额外依赖 |
|---|---|---:|
| [Sharp](lean/Sharp.lean) · `ppt_iff4/5/6` | 三个精确 APPT 区间及越界方向 | 0 |
| [Tangent](lean/Tangent.lean) · `witness_ray`、`fixed_npt` | 固定见证及越界 NPT | 0 |
| [Six](lean/Six.lean) · `direct6`、`sep_iff6`、`appt_asep6` | 秩六外幂证明 | 0 |
| [Soundness](lean/Soundness.lean) · `SOS.sound4/5` | 由有限整数条件推出秩四、五端点 | 0 |
| [RigidSix](lean/RigidSix.lean) · `sos_sound6`、`rigid_sound6` | 由加强整数条件推出秩六可分及取等条件 | 0 |
| [Four](lean/Four.lean)、[Five](lean/Five.lean) · `direct4/5`、`sep_iff4/5` | 无附加数学前提的端点及完整区间 | 5、19 |
| [Wave456](lean/Wave456.lean) · `absolute4/5/6`、`all_three`、`optimal` | 三条归一化射线、合取及对偶最优 | 5、19、0，合取及最优各 24 |
| [SixSOS](lean/SixSOS.lean) · `sos_endpoint6` | 秩六的另一条证书证明 | 9 |
| [LocalClass](lean/LocalClass.lean) · `ppt_classification` | 有核的投影恰好形成一个局部酉轨道 | 0 |
| [ExactRank](lean/ExactRank.lean) · `kernel_line_direct`、`rank_at_cut`、`ppt_by_least`、`fixed_ppt_direct` | 单个投影的偏转置阈值、临界处秩为 8 或 9 | 0 |
| [ContactFace](lean/ContactFace.lean) · `critical_face`、`direct_support`、`critical_stability`、`cone_balls`、`state_balls` | 临界轨道的唯一性、定量稳定性和两种空间的最大相切球 | 0 |
| [Products](lean/Products.lean) · `Short.at_kernel`、`Short.exact_length6` | 该轨道的 12、10、9 项构造及秩六最少项数 | 0 |
| [AllFaces](lean/AllFaces.lean) · `faces4/5/6`、`fixed_threshold` | 所有投影的取等排除、固定投影的可分边界 | 5、19、9，合取 33 |
| [ContactRadii](lean/ContactRadii.lean) · `Contact.radii` | 三个最大半径的代数化简 | 0 |
| [NearSpectrum](lean/NearSpectrum.lean) · `Near.strict_trace`、`Near.near_kernel` | 约束乘积上的严格迹引理、固定临界投影的 PPT 与可分邻域 | 0 |
| [NearZone](lean/NearZone.lean) · `Near.segment_gap` | 由端点可分和取等分类推出整段邻域的通用蕴涵 | 0 |
| [NearSpectrum](lean/NearSpectrum.lean) · `Near.around4/5/6`、`Near.spectral_neighbourhood`、`Near.nearby_values` | 各段及三个闭线段共用的谱邻域，宽度为存在结论 | 5、19、9，合取 33 |
| [BoxExplicit](lean/BoxExplicit.lean) · `Interval.sound_box4/5/6` | 以三个证书完成条件为前提的正收缩判据 | 0 |
| [BoxExplicit](lean/BoxExplicit.lean) · `Interval.box4/5/6` | 三行显式闭谱区间，逐酉共轭 PPT 等价于可分 | 5、19、9 |
| [BoxExplicit](lean/BoxExplicit.lean) · `Interval.beyond_cut`、`fixed_exact`、`explicit_tube`、`common_tube`、`close_values` | 单投影延伸，整段邻域及共同有理宽度 | 33 |
| [TiltStops](lean/TiltStops.lean) · `Tilt.realise`、`both_iff`、`finite_ppt`、`never_stops` | 可指定共同有限阈值、乘积分解和越界见证，无限延伸的例子 | 0 |
| [TiltStops](lean/TiltStops.lean) · `Tilt.finite_sep` | 所有可能的单投影有限可分阈值 | 24 |
| [GapWitness](lean/GapWitness.lean) · `Interval.allowance_pos`、`extra_sep`、`matrix_margin` | 统一正余量、以谱区间为前提的扰动结论、对偶矩阵估计的通用证明 | 0 |
| [GapWitness](lean/GapWitness.lean) · `Interval.buffered_end`、`end_margin`、`support_pt` | 三个绝对端点对任意投影、任意密度矩阵偏转置扰动的结论 | 33 |

**如何理解原生判定。** [Soundness](lean/Soundness.lean) 中的 `Complete` 只存在量化整数表、数组和索引。对每个谱段检查几何覆盖和所有行的二次型，再检查整个内区。通用证明对任意这些输入成立。候选行、三角形索引、表的产生算法均不能自行给出真值。检查器须逐次验证候选对象及覆盖条件。`decide +native` 执行实际的有限等式，并在内核中以编译器产生的判定公理承接真值。使用这些等式的定理还需信任 Lean 编译器、执行时和相应本机编译链。重复运行 `leanchecker` 只重放内核声明，不能重新求值这些公理。干净重编时会重新求值。独立 Python 整数验算提供另一条交叉检查，无法把原生计算自动转成纯内核证明。

## 数学归约

1. [Threshold](lean/Threshold.lean)、[Weights](lean/Weights.lean)、[Schmidt](lean/Schmidt.lean)、[APPT](lean/APPT.lean) 证明上界及可达性所需的配方、权重重排和局部酉标准化。越界的显式投影见 [Sharp](lean/Sharp.lean)。[Tangent](lean/Tangent.lean) 将探针固定在端点，[Support](lean/Support.lean) 给出对偶取等。
2. [Hull](lean/Hull.lean)、[Separation](lean/Separation.lean)、[Dual](lean/Dual.lean) 给出紧凸包、严格分离和迹一分块正见证。[Optimum](lean/Optimum.lean)、[Peak](lean/Peak.lean)、[Stationary](lean/Stationary.lean)、[DefectCap](lean/DefectCap.lean) 给出极值、对易投影、局部扰动与边缘缺陷界。
3. [Nuclear](lean/Nuclear.lean)、[Fourth](lean/Fourth.lean) 推出四阶迹不等式。[Wick](lean/Wick.lean) 用 12 个向量 $(1,u,0),(1,0,u),(0,1,u)$，每个 $u\in\{1,-1,i,-i\}$，每项权 $1/4$。这与 [手证](PROOF.md) 中的 19 项正泛函有相同的相关四次矩。[MinEig](lean/MinEig.lean) 给出 $-1/2$ 下界。[SegreBase](lean/SegreBase.lean)、[Segre](lean/Segre.lean)、[Fifth](lean/Fifth.lean) 用素理想链和 Krull 高度定理控制负特征值数。
4. [Moments](lean/Moments.lean)、[Transfer](lean/Transfer.lean)、[GlobalF](lean/GlobalF.lean)、[GlobalG](lean/GlobalG.lean)、[Levels](lean/Levels.lean) 将纯度与四阶迹转成最大特征值分段。秩六还使用 [SplitG6](lean/SplitG6.lean) 与 [LevelSix](lean/LevelSix.lean)。[Extrapolate](lean/Extrapolate.lean)、[PureEdge](lean/PureEdge.lean) 分开处理非纯外推和纯端点。
5. 取等部分见 [BOUNDARY.md](BOUNDARY.md)。[Rigid](lean/Rigid.lean)、[RigidSix](lean/RigidSix.lean) 排除非纯取等。[Uniqueness](lean/Uniqueness.lean)、[KernelLine](lean/KernelLine.lean)、[LocalRay](lean/LocalRay.lean) 用平方迹与紧性证明唯一性及固定投影的判据。[DirectKernel](lean/DirectKernel.lean)、[ExactRank](lean/ExactRank.lean) 则从偏转置核方程直接得到核维数与秩。已知有核时可改用 [PRODUCTS.md](PRODUCTS.md) 的乘积分解和 [CONTACT.md](CONTACT.md) 的最大相切球，均只依赖 Lean 标准公理。
6. 秩六主证明不需要 2–5 中的 SOS 归约。见 [SIX.md](SIX.md)。[WTrace](lean/WTrace.lean) 的两个显式平方和补齐伴文的系数不足。[Identify](lean/Identify.lean) 将 $9\times18^2=2916$ 个槽位分组，以 `decide +kernel` 验证全部整数恒等式。[Glue](lean/Glue.lean) 把有限可分和还原为 $16(3I-2Q)$。这里的 $Q$ 是秩三互补投影。
7. [相切球](CONTACT.md) 由 [BallAtoms](lean/BallAtoms.lean) 至 [ContactFace](lean/ContactFace.lean) 给出可分余项与半径上下界。[ContactRadii](lean/ContactRadii.lean) 化简三个闭式。[邻域](NEIGHBORHOOD.md) 的严格迹部分由 [NearTests](lean/NearTests.lean) 至 [NearFace](lean/NearFace.lean) 实现。[NearBad](lean/NearBad.lean) 至 [NearCritical](lean/NearCritical.lean) 构造并排除极限见证。[NearSpectrum](lean/NearSpectrum.lean) 接到全段和谱向量。没有设定待证谱的特征值重数。
8. [谱区间](INTERVALS.md) 的形式化由 [BoxEffect](lean/BoxEffect.lean) 开始。固定正收缩、对见证求极值，在 [BoxPeaks](lean/BoxPeaks.lean) 和 [BoxTest](lean/BoxTest.lean) 分别为原见证和外推见证选择投影。[BoxSixLevels](lean/BoxSixLevels.lean) 在较低有理门槛下重做秩六的谱段。[BoxRule](lean/BoxRule.lean) 给出通用蕴涵。[BoxExplicit](lean/BoxExplicit.lean) 连接具体的有限检查和谱区间、单投影判据、统一邻域。
9. [指定停止参数](TILTED.md) 由 [TiltCurve](lean/TiltCurve.lean) 至 [TiltStops](lean/TiltStops.lean) 实现。`realise` 的同一个存在量词同时给出投影、两种停止条件、停止处的短分解、单位核向量及归一化见证期望。`finite_sep` 还需要全局可分下界来排除更早停止的可能。

