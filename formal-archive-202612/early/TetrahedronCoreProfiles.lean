import Std.Tactic

/-!
# 每条实际超边的三张链接表给出的四面体自由密度判据

设 H 是确定性无四面体三元核，u₀,u₁,u₂ 是一张有序的超边。有限图中可任取，
极限中取几乎每张边。L_i(v,w)=H(u_i,v,w)，N_ij={v:H(u_i,u_j,v)=1}，
D_ij=μN_ij。任选可测集 I_i，要求 I_i 在 L_i 内独立，且 I_i 和 N_{i,i+1}
不交（下标模三，零测例外允许）。令

    q = (Σ_i μI_i + 2Σ_{i<j} D_ij)/9，   d = (Σ_i 根度(u_i))/3。

则 d-5/9 ≤ (21/8)(5/9-q)。因此在每根度等于 p 的普通密度极值中，
p>5/9 会强制每一张典型边、每套如此选择的独立集都有
q≤5/9-(8/21)(p-5/9)。无须顶点划分、有限秩、三值假设或方差限制。
可取每个 L_i 删去 N_{i,i+1} 后的最大独立集；对所有近似最大集应用界也足够。

证明。对根 x 记一个三顶点含自环的普通图 F_x。对角 i 表示 x∈I_i；非对角
ij 表示 H(u_i,u_j,x)=1。其有序格数 s(x)（自环计一，非对角边计二）
的期望为 9q。三个非对角不能齐全，因为核心是超边。格 ii、i(i+1) 不能
同时出现，因为 I_i∩N_{i,i+1} 为空。六格掩码依次用 00、01、02、11、
12、22 编号；上面四个禁止掩码分别是 22、3、24、36，余下 26 张表均有
s≤5。设 t=5-s。两个独立根 x,y 共同看到的锚类 S={i:H(u_i,x,y)=1}
是 F_x∩F_y 的独立集。自环由 I_i 的独立性排除；两不同锚类由四面体排除。

下方整数向量 v_F 以 1200 为公分母。对每张有序表对及任一上述独立集 S，
Lean 检验

    |S| + ⟨v_F,v_G⟩ ≤ 5/3 + (7/16)(t_F+t_G)。

对 x,y 取独立平均，内积项变成 ‖Ev_F‖²≥0，且 E|S|=3d。因此还有
d-5/9 + ‖Ev_F‖²/3 ≤ (21/8)(5/9-q)。向量的寻找用过数值优化；
下面的判号只用整数。几乎处处与取期望的论证在上文。

在确定性普通极值中任取几乎每个根的一套最大独立集 O_i。
TetrahedronExtremalLinks.lean 给 μO_i=p-‖z_i‖²，而 D_ij=p-⟨z_i,z_j⟩。
对几乎每一张有序实际边，将 O_i 中与 N_{i,i+1} 相交的部分删去作为 I_i，
记三次被删的质量之和为 E。代入前式直接给出

    ‖(z₀+z₁+z₂)/3‖² + E/9 ≥ (29/21)(p-5/9)。

这一步对三根之间的弧没有要求。若采用上述文件的内生定向，且三根既成面
又成有向三循环，则出邻集 O_i 已与 N_{i,i+1} 不交，此时 E=0，故

    ‖(z₀+z₁+z₂)/3‖² ≥ (29/21)(p-5/9)。

在方差恰为 5/324 的均匀六类等号构造上，同层各选一个大部的类型，三者
构成有向循环超边。在该循环取真实出邻集，三个独立集质量各为 1/3，三个
跨类共度各为 2/3，给 q=5/9。这些量可在下方直接重算。对原题仍缺从一般
普通极值推出至少一张典型边能令 q 达到 5/9，或推出其他矛盾。
-/

namespace TetrahedronCoreProfiles

private def cells : List (Nat × Nat) := [(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)]
private def bit (mask i : Nat) : Bool := (mask / 2^i) % 2 == 1
private def valid (a : Nat) : Bool := [22,3,24,36].all fun f => (a &&& f) != f
private def size (a : Nat) : Nat := ((List.range 6).map fun i =>
  if bit a i then (if i == 0 || i == 3 || i == 5 then 1 else 2) else 0).sum
private def subSize (h : Nat) : Nat := ((List.range 3).filter (bit h)).length
private def internalMask (h : Nat) : Nat := (cells.zipIdx.map fun (e,i) =>
  if bit h e.1 && bit h e.2 then 2^i else 0).sum

private abbrev Vec := Int × Int × Int × Int
private def dot (a b : Vec) : Int :=
  a.1*b.1 + a.2.1*b.2.1 + a.2.2.1*b.2.2.1 + a.2.2.2*b.2.2.2
private def profiles : List (Nat × Vec) := [
  (0,(0,0,0,0)),
  (1,(0,0,0,0)),
  (2,(13,-27,13,0)),
  (4,(13,13,-27,0)),
  (5,(276,276,-551,0)),
  (6,(124,-249,124,815)),
  (8,(0,0,0,0)),
  (9,(13,13,-27,0)),
  (10,(276,-551,276,0)),
  (12,(276,276,-551,0)),
  (13,(951,124,-1076,-376)),
  (14,(800,-400,-400,0)),
  (16,(-27,13,13,0)),
  (17,(-551,276,276,0)),
  (18,(-249,124,124,815)),
  (20,(124,124,-249,815)),
  (21,(-400,800,-400,0)),
  (32,(0,0,0,0)),
  (33,(-27,13,13,0)),
  (34,(276,-551,276,0)),
  (40,(13,-27,13,0)),
  (41,(0,0,0,-39)),
  (42,(124,-1076,951,-376)),
  (48,(-551,276,276,0)),
  (49,(-1076,951,124,-376)),
  (50,(-400,-400,800,0))]

theorem complete_tables : ((List.range 64).filter valid == profiles.map Prod.fst) = true ∧
    (profiles.all fun (a,_) => decide (size a ≤ 5)) = true := by decide

private def subsets := (List.range 8).map fun h => (internalMask h,subSize h)
private def cover (a b : Nat × Vec) : Bool :=
  let overlap := a.1 &&& b.1
  let cost := (5 - size a.1) + (5 - size b.1)
  let budget : Int := 1200^2 * (80 + 21*(cost : Int)) - 48*dot a.2 b.2
  subsets.all fun (mask,k) => overlap &&& mask != 0 || decide (48*1200^2*(k : Int) ≤ budget)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem certificate :
    (profiles.all fun a => profiles.all fun b => cover a b) = true := by decide

private def arrow (a b : Nat) : Bool :=
  let d := (b/2+3-a/2)%3
  (d == 1 && a%2+b%2 < 2) || (d == 2 && 2 ≤ a%2+b%2)
private def edge (a b c : Nat) : Bool :=
  !(a/2 == b/2 && b/2 == c/2) &&
    !((arrow a b && arrow a c) || (arrow b a && arrow b c) || (arrow c a && arrow c b))
private def rootCheck (v : List Nat) : Bool :=
  v.all (fun i => ((List.range 6).filter (arrow i)).length == 2) &&
  v.all (fun i => v.all fun j => i == j || ((List.range 6).filter (edge i j)).length == 4)
theorem equality_reference : edge 0 2 4 = true ∧ edge 1 3 5 = true ∧
    rootCheck [0,2,4] = true ∧ rootCheck [1,3,5] = true := by decide

end TetrahedronCoreProfiles
