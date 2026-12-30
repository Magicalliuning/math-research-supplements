import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Card

/-!
# 多项式阶置换群附近的生成集

以下推导使用一条已发表的增长定理。文件中的两个 Lean 定理核验词的误差累积与计数碰撞。

**结论。** 固定 D > 0 和 0 < ε < 1。当 n 足够大时，令 S 为 A_n 的任意生成集。
设 K ≤ Sym(n) 的阶至多 n^D，且 S 的每个元素都与 K 中某个元素至多在 k 个点上不同。
置 R = ⌈n^ε⌉。存在一个由 S 及其逆元写成的非恒等词，长度至多 2R，移动点数至多 2Rk。
因此若 k ≤ n^(1−δ)，其中 ε < δ ≤ 1 固定，则对充分大的 n，移动点数至多 n/3。

**词球的增长。** B(r) 表示 S 的对称词度量中，以恒等元为中心的闭球。证明 |B(R)| > n^D。
反设 |B(R)| ≤ n^D。选择固定整数 d > D/ε，则 |B(R)| ≤ R^d |B(1)|。对 Cayley 图
及其左正则 A_n 作用应用 Tessera–Tointon 的推论 2.4，取 λ=1/2。当 R 达到该推论的门槛，
得到正规子群 H，其轨道直径至多 √R，而 A_n/H 有一个指数有常数上界的幂零正规子群。
若 H 是平凡群，则由 A_n 的非阿贝尔单性，该幂零正规子群只能平凡，其指数 |A_n| 超出常数。
故 H=A_n，整张图的直径至多 √R。于是 B(R)=A_n，但 n!/2 > n^D，矛盾。
此推导中的门槛依赖 D、ε，与 S 和 K 无关。

**取两个相同标记。** 给 S 的每个字母选一个邻近的模型置换；其带负号的字母取该置换的逆。
对 B(R) 中的每个实际群元素只选一个最短词，并把对应的模型词在 K 中的乘积作为标记。
两端的 Hamming 距离（不归一化）至多 Rk，因为该距离双侧不变并满足三角不等式。
|B(R)|>|K| 迫使两个不同实际元素取得同一标记。把第一个词乘上第二个的逆即得所述界。

例如 n=p 为素数时，仿射群 x ↦ ax+b（a≠0）有 p(p−1) 个元素；上面的条件允许每个
生成元有自己的 a,b 和例外点集。模型只需是共同的一份置换群，K 本身不需要包含于 A_n。

**另一种无模型的充分条件。** 固定任意 t 点。若 |B(R)| > n(n−1)⋯(n−t+1)，则两个
不同的实际元素在这 t 点上的像完全相同；第二个的逆乘以第一个就在这 t 点上恒等。取
 t=⌈2n/3⌉ 可得到小支撑词。上述词球增长结论仅对每个固定 D 给出 n^D 的下界，
不能达到这里随 n 增长的标记数。对任意 S 得到原猜想所需的统一推导仍然缺失。

**为何不能给所有原始生成元找到这样的共同模型。** 固定 D>0，并令 n 沿奇数趋于无穷。
取 L=⌈C log n⌉，P 为 [L,2L] 中的素数集合。C 是仅依赖 D 的充分大常数。记
 m=⌊(n−3)/(2L |P|)⌋。取 x 为 (1 2 3) 与每个 p∈P 的 m 个互不相交的 p-循环的乘积，
其余点不动；取 a=(1 2 … n)。两者均为偶置换。令 Q 为 P 中所有素数的乘积。Q 与 3 互素，
故 x^Q 是 (1 2 3) 或其逆；用 a 共轭可得到所有相邻三循环，故 a,x 生成 A_n。
由素数定理，|P|∼L/log L，故 log Q ≤ |P| log(2L)=O_D(log n)。这也证明 x^Q 的原始
词长至多是 n 的一个固定次幂。

对任何阶至多 n^D 的置换 y，其阶至多被 P 中的 D log n/log L 个不同素数整除；选取 C
足够大，则这些素数至多占 |P| 的一半。对于其余每个 p，x 的每个 p-循环中至少有一处
x 与 y 取值不同，否则该循环也是 y 的循环。于是距离至少为 m |P|/2，即 Ω_D(n/log n)。
这一估计对所有坐标标记同时成立，因为它只用到阶和循环类型。每个大小至多 n^D 的模型群中，
所有元素的阶都至多 n^D。这排除了在上述距离 n^(1−δ) 内同时近似所有生成对的统一断言。

增长定理原文见 https://arxiv.org/html/1908.06044#S2.Thmprop4 。
-/

namespace BabaiSeressWordBall

/-- Hamming distance is bi-invariant. Evaluating the same list in two
    alphabets therefore accumulates at most one letter error per occurrence. -/
theorem wordError {ι G : Type*} [Group G] (δ : G → G → ℕ)
    (self : ∀ a, δ a a = 0) (tri : ∀ a b c, δ a c ≤ δ a b + δ b c)
    (left : ∀ h a b, δ (h * a) (h * b) = δ a b)
    (right : ∀ h a b, δ (a * h) (b * h) = δ a b)
    (s t : ι → G) (k : ℕ) (near : ∀ i, δ (s i) (t i) ≤ k) (w : List ι) :
    δ (w.map s).prod (w.map t).prod ≤ w.length * k := by
  induction w with
  | nil => simp [self]
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.succ_mul]
    calc
      _ ≤ δ (s i * (w.map s).prod) (s i * (w.map t).prod) +
          δ (s i * (w.map t).prod) (t i * (w.map t).prod) := tri _ _ _
      _ ≤ w.length * k + k := by rw [left, right]; exact Nat.add_le_add ih (near i)

/-- Each index in B names a distinct actual group element. More such elements
    than model labels force a short nonidentity discrepancy of small support. -/
theorem collision {B K G : Type*} [Fintype B] [Fintype K] [Group G]
    (actual : B → G) (label : B → K) (model : K → G)
    (distinct : Function.Injective actual) (more : Fintype.card K < Fintype.card B)
    (δ : G → G → ℕ) (symm : ∀ a b, δ a b = δ b a)
    (tri : ∀ a b c, δ a c ≤ δ a b + δ b c)
    (right : ∀ h a b, δ (a * h) (b * h) = δ a b)
    (cost : G → ℕ) (R E : ℕ) (lengthBound : ∀ x y, cost (actual x * (actual y)⁻¹) ≤ 2 * R)
    (errorBound : ∀ x, δ (actual x) (model (label x)) ≤ E) :
    ∃ x y, actual x * (actual y)⁻¹ ≠ 1 ∧ cost (actual x * (actual y)⁻¹) ≤ 2 * R ∧
      δ (actual x * (actual y)⁻¹) 1 ≤ 2 * E := by
  classical
  have noninj : ¬ Function.Injective label := fun inj =>
    (Nat.not_le_of_lt more) (Fintype.card_le_of_injective label inj)
  simp only [Function.Injective, not_forall] at noninj
  obtain ⟨x, y, lab, ne⟩ := noninj
  refine ⟨x, y, (fun eq => ne (distinct (mul_inv_eq_one.mp eq))), lengthBound x y, ?_⟩
  have h₁ := errorBound x
  have h₂ := errorBound y
  rw [lab] at h₁
  calc
    δ (actual x * (actual y)⁻¹) 1 = δ (actual x) (actual y) := by
      simpa using right (actual y)⁻¹ (actual x) (actual y)
    _ ≤ δ (actual x) (model (label x)) + δ (model (label x)) (actual y) := tri _ _ _
    _ ≤ 2 * E := by
      rw [lab, symm (model (label y)) (actual y), Nat.two_mul]
      exact Nat.add_le_add h₁ h₂

end BabaiSeressWordBall

#print axioms BabaiSeressWordBall.wordError
#print axioms BabaiSeressWordBall.collision
