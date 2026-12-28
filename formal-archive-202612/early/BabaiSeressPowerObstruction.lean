import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# 交错群中的单生成元幂、模型距离与混合词

原问题是所有生成集上的多项式直径上界。本文给出检验两种提取短词办法的同一个生成对。
文末的四个 Lean 引理涉及实际置换和轨道，分别处理幂和 Hamming 距离。下列素数估计、
随机标号和生成性论证是数学证明，其结论没有作为 Lean 定理声明。

## 循环型与原始词长

令 n 趋于无穷且取素数。固定 0<β<1/2，取 L=⌈n^β⌉，P 为 [L,2L] 中的素数，
B 为这些素数之和，m=⌊(n−3)/B⌋。令 x 包含一个已标记的三循环、每个 p∈P 的 m 个 p-循环。
再遍历 P，若剩余位置足够，就加一个相应循环。初始余量小于 B，至少有一项放不下，最终余量小于 2L。
余量作为不动点，每种素数长度的循环数为 m 或 m+1。令 a 为一个 n-循环。
若被标记三循环为 (v,a(v),a²(v))，则 a,x 生成 A_n。二者都是偶置换；Q=∏P 与 3 互素，
x^Q 恰好是该三循环或其逆。与 a 的幂共轭后得到生成 A_n 的相邻三循环。这里只用于判定生成性。
按素数定理 log Q∼L，故这些指数 Q 超出每个固定的 n 的幂。

对任何固定 C>0 及 1≤e≤n^C，整除 e 的 P 中素数个数不超过 C log n / log L=O_{C,β}(1)。
素数定理给出 |P|∼L/log L 和 B∼3L²/(2 log L)。x^e 固定的点至多为 2L(m+1)
乘以该素数个数，再加至多 2L+3 个例外点。总数为 O_{C,β}(n log n/L+L)=o(n)。非恒等的 a 的幂没有不动点。

对任意固定 D>0 及阶至多 n^D 的置换 y，除 O_{D,β}(1) 个例外外，P 中的素数均不整除 y 的阶。
对于每个这样的 p，x 的每个 p-循环上都至少有一个箭头与 y 不同。因此 x 与 y 的 Hamming 距离
至少为 m (|P|−O_{D,β}(1))=Ω(n/L)。这对每种坐标标号同时成立。特别是若 β<δ，就没有
大小至多 n^D 的公共模型能把每个生成元的误差压到 n^(1−δ)。

## 混合词与标号

把所有循环按 a 的循环次序布置在连续区间内，并令 x 在每个区间内递增一步再环回。
所有不动点作为一个连续区间（可为空）。比较 ax 与 xa 时，只有当输入点或其 a 像是某个
区间的末端，两者才可能不同。因此 [a,x] 移动的点数至多为区间数的两倍，即 O(n/L)。
它不是恒等，因为生成群非阿贝尔。这个四字母词说明只看原始生成元的所有幂会遗漏可用短词。

也可以用完全相同的循环型得到相反的短半径行为。固定 0<γ<min(β,1/3)，令 r=⌊n^γ⌋。
先对 a 和 x 独立、均匀地重新标号，再要求标记三循环的两个箭头沿 a 连续。存在满足该要求的
标号，使下面每个词都移动超过 2n/3 个点：词由 1 到 r 段交替的生成元幂组成，每段的
指数绝对值在 1 与 E=⌊exp((log n)²)⌋ 之间，a 的指数模 n 不能为零。这允许任意固定多项式范围的非恒等幂。

证明如下。每个颜色分别用独立均匀双射把模型的 n 个位置映到共同点集。任一允许的 x 幂，其指数
最多有 (log n)²/log L 个来自 P 的素因子。因此每段至多固定 M=2L+3+2L(m+1)(log n)²/log L 个位置。
a 的任何允许幂没有不动点。
对该词从 t=⌊n/(2048 r²)⌋ 个独立均匀起点依次试验，记录已经揭示的双射配对、起点以及沿路
到达的点。一次试验成功是指起点及每段的终点均未在先前出现；这保证词移动了起点。试验遇到
碰撞就停止，保留所揭示的配对。至多 tr 段贡献 2tr 个配对，另外至多 t 个起点，因此先前的
环境点及每种颜色的已揭示位置均不超过 H=4tr。一次试验的起点重复的概率至多 H/n。
若当前段以前均成功，输入点在当前颜色下没有配对：上一段颜色不同，且其输出此前从未出现。
输入的原像在未配对位置中均匀。施加模型幂后落在固定位置或已配对位置的概率至多
(M+H)/(n−H)。否则再揭示输出的标号，它在余下环境点中均匀；命中已见点的概率至多
H/(n−H−1)。因此每次试验在任意此前记录下的失败概率至多
 H/n + r*((M+H)/(n−H)+H/(n−H−1)) < 1/16
（n 充分大；M=O(n(log n)²/L+L)，rM/n→0，rH/n≤1/512）。所有试验都失败的概率至多 (1/16)^t。
若给定标号使该词至少固定 n/3 个点，所有随机起点都被固定的概率至少为 (1/3)^t，且这一定
导致所有试验失败。故这些标号的概率至多 (3/16)^t。可选的词少于 (4E+1)^(r+1)；
由 γ<1/3，t/(r(log n)²)→∞，且 t/log n→∞，并集上界是 o(n⁻²)。另一方面，在独立均匀的 n-循环中，
两条指定连续箭头出现的概率恰好是 1/((n−1)(n−2))。所以存在既满足生成条件又避开上述
所有坏事件的标号。这个结论限制了两种生成元之间切换的次数。多项式长度且切换次数超过 r 的小支撑词仍有可能存在。

同一论证还能把所有这些词的不动点数同时压到 o(n)。取 t=⌈10r(log n)²⌉，保留上式中
失败概率的上界 q=H/n+r*((M+H)/(n−H)+H/(n−H−1))。此时 q→0，因为 3γ<1 且 rM/n→0。
固定一个词 w，记 F 为随机标号下的不动点比例。给定标号后所有 t 个独立起点均被固定的概率为 F^t，
故 E[F^t]≤q^t，进而 Pr(F≥2q)≤2^(−t)。上一段的词数乘上 2^(−t) 仍是 o(n⁻²)，
所以存在满足生成条件的标号，使这些词全都移动至少 (1−2q)n 个点。

## 正面结果：同一类生成对的混合词的幂

现在允许标记三循环位于任何位置。对于素数 n≥7，每一组标号仍生成 A_n：含 n-循环的群在
素数个点上传递，因而本原。它还含有三循环 x^Q。Jordan 的素循环定理适用（3≤n−3），
故包含 A_n。各生成元均为偶置换，故生成群恰为 A_n。巨大指数 Q 依然只用于判断生成性。

独立、均匀地重新标号。以至少 log(3/2)−o(1) 的概率，存在 2n/3≤k≤n−⌈n^(3/4)⌉，使得 (ax)^k
非恒等并移动至多 n−k 个点。其实际长度为 2k<2n。这一事件可与前一节同时对所有
少段数词的限制相交，所得概率下界不变，因为去掉的坏标号概率为 o(1)。

首先，ax 的分布与 A_n 上均匀分布的全变差距离趋于零。这里用到 Teyssier–Thévenin 的
共轭类乘积混合定理；独立标号分别是两个完整 S_n 共轭类上的均匀元素。其符号均为正。
按该文式 (1.2)，n-循环的轨道增长指标 E 等于 1/n；按式 (7.16)，对于有 f 个不动点
的 x，有 E(x)≤1−log(n/max(f,1))/(2 log n)。此处 f<2L=o(n)，两项和与 1 的差乘
log n 趋于正无穷。命题 7.3 因此适用。原文 https://arxiv.org/html/2411.04347 。

其次，均匀偶置换有一个 k-循环的概率恰为 1/k，因为 k>n/2，余下 m=n−k≥2 个点有
且只有一半置换满足所需奇偶性。不同 k 的事件互斥。给定这个循环后，余部 h 是指定符号类的
均匀置换。若 h^k=1，其每个点所在的循环长度都必须整除 k。在 S_m 的均匀分布下，属于长度 d
的循环的点数期望恰为 1（1≤d≤m）。故 h^k=1 的无条件概率至多 τ(k)/m；限制到任一
符号类至多乘以 2。因 τ(k)≤2√k、m≥n^(3/4)，这个上界一致趋零。所以所需事件概率至少为
 (1−O(n^(−1/4))) Σ_{⌈2n/3⌉≤k≤n−⌈n^(3/4)⌉} 1/k → log(3/2)。
在这个事件中，k-循环被 (ax)^k 逐点固定，而余部确实移动了点。此概率是对输入生成对的随机
标号取的，尚不能推出对任意给定生成对存在这样的 k，也没有给出原猜想的统一上界。

## 局部统计不能保证单个样本的幂具有小支撑

固定正整数 t。对一切充分大的 n，存在 A_n 上的概率分布 μ，具有以下同时成立的性质。

* 在任意 t 个互不相同的输入点上，输出在有序互异 t 元组中精确均匀。
* μ 在 S_n 共轭下不变，μ 的卷积算子正半定。
* μ 的支撑中每个非恒等置换 g，对所有 1≤e≤exp((log n)^(3/2))，g^e 的不动点数
  一致为 O_t(n/√log n+(log n)^4)，即 o(n)。

这里 μ 的支撑包含恒等元。结论并不要求样本是来自某个指定生成集的短随机游走，也不限制
两个不同样本之积的循环结构。因而不能从这个构造推出 A_n 的直径下界。

**匹配小循环的统计。** 对 1≤j≤t 记 X_j 为长度 j 的循环数。对于所有非平凡的分拆
λ=(n−r,ν)，其中 1≤r≤t、ν 为 r 的分拆，其通常特征标是 X₁,…,X_t 的一个稳定多项式 P_ν。
可由 Jacobi–Trudi 恒等式直接看出：对第一行展开，剩余子式是与 n 无关、次数 m≤r 的
对称函数，与 h_(n−m) 相乘。把子式按齐次完全对称函数的乘积展开，相应诱导平凡特征标
计数被置换稳定的有序块；除第一块外的块总大小 m，所以只涉及长度至多 m 的循环。

这个展开在 n≥2t 时有效，此时所有 (n−r,ν) 都是分拆。用 S_(2t) 的全部置换 σ 的
小循环计数作为有限清单，故任何一项的小循环总共最多占 2t 个点。以 μ_ν[N]=(N−r,ν)
标记两个次数 N=2t,n 的对应不可约表示，r=0 时也包括平凡表示。

**实现指定循环型。** 对上述有限清单中的一个计数向量，用所规定的小循环占去 c=O_t(1)
个点。令 L=⌈(log n)²⌉，P 为 [L,2L] 中的素数，B=Σ_{p∈P}p。对每个 p 放入
 m=⌊(n−c)/B⌋−1 个 p-循环，余量 R 在 B 和 2B 之间（含左端）。把余量做成一个长循环，
或分为两个近乎等长的长循环。两种选择符号相反，选使置换为偶的那种。所有填入的循环都长于 t。
由素数定理，B 与 L²/log L 同阶。对指数 e，P 中整除 e 的素数个数至多 log(e)/log L。
因此固定点数至多 c+2B+2Lm log(e)/log L，给出上述一致上界。每个非恒等支撑类都如此。

**同时得到精确均匀和正半定。** 放 η=n^(−t−1/2) 的质量在恒等元。对均匀随机 σ∈S_(2t)，
其对应完整 S_n 共轭类均匀分布的混合权重密度取为
 w(σ)=1−η Σ_{0≤r≤t, ν⊢r} d_{μ_ν[n]} χ^{μ_ν[2t]}(σ)。
因 d_{μ_ν[n]}≤n^t，有限和给出 w(σ)=1+O_t(n^(−1/2))，故最终全部为正。
在 S_(2t) 上取平均，平凡特征标给出 E[w]=1−η；其余低层特征标两两正交，
各自加权平均恰好是 −η d_{μ_ν[n]}。加入恒等元后，非平凡低层特征标矩都精确为零。
t 元组的置换表示是从 S_(n−t) 诱导的平凡表示，分支法则
说明其非平凡成分都在这些层。中心分布在每一成分上按相应的归一化特征标矩作标量乘法，
所以该算子在 t 元组上恰为均匀投影。转置分拆对应乘符号特征标，在偶置换上的值也相同。

对余下的不可约成分，Teyssier–Thévenin 引理 6.1 给出 d_λ≥c_t n^(t+1)：转置后令较长者为首行，
其余格数 r≥t+1；有界 r 直接用该引理 (a)，6(t+1)≤r≤n^(2/3) 时用 n^(r/6)，
更大 r 用 (b) 的指数下界。在构造的非恒等类上，小于 L 的循环共占 O_t(1) 个点。
按论文式 (1.2)，E(g)≤O_t(1/log n)+1/L。由定理 1.6，所有高层的归一化特征标绝对值
至多 d_λ^(−1+O_t(1/log n))=O_t(n^(−t−1))，小于 η/(1−η)。因此加入的单位元质量使高层
标量非负。平凡、符号及低层的标量已知，得到 S_n 正则表示上的卷积正半定。由于 μ 支撑
在 A_n 中，把算子限制到支撑在 A_n 上的函数即可得到 A_n 上的正半定性。

**乘两个样本会怎样。** 此处的反例针对单样本取幂。实际上，对构造中任一非恒等支撑元素 g，
独立取 h∼μ。以至少 log(3/2)−o(1) 的概率，存在 k<n，使 (gh)^k 非恒等且移动至多 n/3 个点，
其中 o(1) 对 g 一致。固定 h 的非恒等共轭类后，对任何共轭不变事件，固定 g 和随机 h 的
概率与重新独立均匀共轭 g 再乘 h 的概率相同。这一步只断言循环型事件的概率相同。
两个非恒等类的 E 指标都是 O_t(1/log n)+1/L，故由 Teyssier–Thévenin 命题 7.3，
两个独立均匀共轭类元素乘积与均匀 A_n 的全变差趋零。清单只依赖 t，取最大误差仍趋零。
丢掉 h=1 仅损失 η=o(1) 的质量。再用上节针对均匀 A_n 的长循环及余部非恒等估计，即得概率下界。
若能用给定生成集在半径 R 内实现上述 h 分布，且 g 也在该球中，所得词的展开长度至多 2Rn。
构造本身没有给出这项可达性。因而它既排除了单样本局部统计的推理，也没有给出多样本路线的反例。

这里的有限混合、特征标估计和存在性是数学推导。`spectral_floor` 与 `power_fixed_card`
分别核验加入单位元质量的标量不等式及幂的不动点精确计数。特征标界和维数界出自
https://arxiv.org/html/2411.04347 。
-/

namespace BabaiSeressPower

/-- A marked trajectory on which two permutations have the same arrows
    has the same endpoint as long as it stays in the marked set. -/
theorem agree_powers {α : Type*} (x y : Equiv.Perm α) (U : Set α)
    (invariant : ∀ z ∈ U, x z ∈ U) (agree : ∀ z ∈ U, x z = y z)
    (a : α) (ha : a ∈ U) (t : ℕ) : (x ^ t) a = (y ^ t) a := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih =>
    simp only [pow_succ, Equiv.Perm.mul_apply]
    exact (ih (x a) (invariant a ha)).trans (congrArg (fun z => (y ^ t) z) (agree a ha))

/-- A point of incompatible period forces a disagreement somewhere on
    its invariant block whenever the comparison permutation has exponent t. -/
theorem block_disagreement {α : Type*} (x y : Equiv.Perm α) (U : Set α)
    (invariant : ∀ z ∈ U, x z ∈ U) (a : α) (ha : a ∈ U) (t : ℕ)
    (excluded : ¬ MulAction.period x a ∣ t) (model : y ^ t = 1) :
    ∃ z ∈ U, x z ≠ y z := by
  classical
  by_contra! agree
  apply excluded
  apply MulAction.pow_smul_eq_iff_period_dvd.mp
  change (x ^ t) a = a
  simpa [model] using agree_powers x y U invariant agree a ha t

/-- A power fixes a chosen cycle pointwise. One incompatible point period
    ensures that the power remains nonidentity on the complement. -/
theorem mixed_power_seed {α : Type*} [Fintype α] [DecidableEq α]
    (g : Equiv.Perm α) (k : ℕ) (U : Set α) [DecidablePred (· ∈ U)]
    (fixed : ∀ z ∈ U, MulAction.period g z ∣ k) (b : α)
    (outside : ¬ MulAction.period g b ∣ k) :
    g ^ k ≠ 1 ∧ Fintype.card {z : α // (g ^ k) z ≠ z} ≤ Fintype.card {z : α // z ∉ U} := by
  have fixes (z : α) (hz : z ∈ U) : (g ^ k) z = z :=
    MulAction.pow_smul_eq_iff_period_dvd.mpr (fixed z hz)
  constructor
  · intro h
    apply outside
    apply MulAction.pow_smul_eq_iff_period_dvd.mp
    change (g ^ k) b = b
    simp [h]
  · let f : {z : α // (g ^ k) z ≠ z} → {z : α // z ∉ U} := fun z =>
      ⟨z.val, fun hz => z.property (fixes z.val hz)⟩
    apply Fintype.card_le_of_injective f
    intro i j h
    exact Subtype.ext (congrArg (fun z : {z : α // z ∉ U} => z.val) h)

/-- Count points forced to move under a power using an injection into
    points on the designated cycles with length not dividing the exponent. -/
theorem moved_count {α I : Type*} [Fintype I] [Fintype α] [DecidableEq α]
    (x : Equiv.Perm α) (t : ℕ) (vertex : I → α) (unique : Function.Injective vertex)
    (excluded : ∀ i, ¬ MulAction.period x (vertex i) ∣ t) :
    Fintype.card I ≤ Fintype.card {z : α // (x ^ t) z ≠ z} := by
  classical
  let f : I → {z : α // (x ^ t) z ≠ z} := fun i => ⟨vertex i, fun h =>
    excluded i (MulAction.pow_smul_eq_iff_period_dvd.mp h)⟩
  exact Fintype.card_le_of_injective f (fun i j h => unique (congrArg Subtype.val h))

/-- Every disjoint marked cycle of a forbidden period contributes a
    different mismatched arrow to the Hamming distance. -/
theorem distance_count {α I : Type*} [Fintype α] [Fintype I] [DecidableEq α]
    (x y : Equiv.Perm α) (blocks : I → Set α) (base : I → α)
    (inside : ∀ i, base i ∈ blocks i) (invariant : ∀ i z, z ∈ blocks i → x z ∈ blocks i)
    (unique : ∀ i j z, z ∈ blocks i → z ∈ blocks j → i = j)
    (t : ℕ) (excluded : ∀ i, ¬ MulAction.period x (base i) ∣ t) (model : y ^ t = 1) :
    Fintype.card I ≤ Fintype.card {z : α // x z ≠ y z} := by
  classical
  have witness (i : I) := block_disagreement x y (blocks i) (invariant i)
    (base i) (inside i) t (excluded i) model
  let f : I → {z : α // x z ≠ y z} := fun i => ⟨(witness i).choose, (witness i).choose_spec.2⟩
  apply Fintype.card_le_of_injective f
  intro i j h
  have eqv : (witness i).choose = (witness j).choose := congrArg Subtype.val h
  exact unique i j _ (witness i).choose_spec.1 (eqv ▸ (witness j).choose_spec.1)

/-- Small negative normalized character ratios away from the identity
    become nonnegative after adding the stated identity mass. -/
theorem spectral_floor {I : Type*} [Fintype I] (w c : I → ℝ) (η b : ℝ)
    (weights : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    (floor : ∀ i, -b ≤ c i) (unit : η ≤ 1) (compensates : (1-η)*b ≤ η) :
    0 ≤ η + (1-η)*(∑ i, w i * c i) := by
  have lower : ∑ i, w i * (-b) ≤ ∑ i, w i * c i :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (floor i) (weights i))
  rw [← Finset.sum_mul, mass, one_mul] at lower
  have h := mul_le_mul_of_nonneg_left lower (sub_nonneg.mpr unit)
  linarith [mul_neg (1-η) b]

/-- Exact period-by-period accounting, including fixed points and the
    small cycles retained to prescribe tuple moments. -/
theorem power_fixed_card {α : Type*} [Fintype α] [DecidableEq α] (g : Equiv.Perm α) (e : ℕ) :
    Fintype.card {z : α // (g ^ e) z = z} =
      Fintype.card {z : α // MulAction.period g z ∣ e} := by
  classical
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro z
  change (g ^ e) • z = z ↔ MulAction.period g z ∣ e
  exact MulAction.pow_smul_eq_iff_period_dvd

end BabaiSeressPower

#print axioms BabaiSeressPower.agree_powers
#print axioms BabaiSeressPower.block_disagreement
#print axioms BabaiSeressPower.moved_count
#print axioms BabaiSeressPower.distance_count
#print axioms BabaiSeressPower.mixed_power_seed

#print axioms BabaiSeressPower.spectral_floor
#print axioms BabaiSeressPower.power_fixed_card
