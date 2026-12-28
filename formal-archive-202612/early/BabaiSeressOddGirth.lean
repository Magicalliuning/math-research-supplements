import BabaiSeressDiameterTransfer

/-!
# 交错群的直径与最短奇圈

书面归约如下。令 D(n) 为题库的最大直径，q(n) 为 A_n 的无单位元对称生成集
所给无向 Cayley 图的最大奇围长。n ≥ 9 时有

    q(n) ≤ 2D(n)+1,     D(n) ≤ 2n(4I−2)q(n−4),     I = n(n−1)(n−2)(n−3)/2.

第一式中 A_n 无 C₂ 商，所以图非二分：若二分，则从单位到每个顶点的路径长度
奇偶性给出到 C₂ 的满同态。以单位为根取 BFS 树。某条边两端的树距离同奇偶，
故该边和树路给出一个长度至多 2D(n)+1 的奇闭步，从中取出奇圈。

第二式中固定任意双换位 d。四个移动点之外记作 Ω。子群
H=⟨d⟩×Alt(Ω) 在 A_n 的指数为 I。对于原生成集 S 的对称化，在陪集 Schreier 图
中取以单位陪集为根的树。树路长至多 I−1，每条边给出一个长度至多 2I−1 的
Schreier 生成元，所有这些词生成 H。第一个坐标的群写作 {+1,−1}，其中 −1
表示 d。选一个第一坐标为 −1 的生成元 r，将第一坐标为 +1 的每个 w 改为 wr。
r 本身仍在，故还能通过 (wr)r⁻¹ 生成 w。新字母及其逆元的第一坐标都是 −1，
原字长至多 4I−2。它们在 Ω 上的投影生成 A_(n−4)。若投影含单位元，已经得到 d。
否则在投影图上取一个最短奇圈，逐字提升，乘积的两个坐标恰为 (−1,1)。
按此法每个指定双换位原字长至多 (4I−2)q(n−4)。对互异的 a,b,c 再取两个新点
u,v，得到 (abc)=((ab)(uv))((bc)(uv))。每个偶置换可分解成至多 n 个三循环，
故得第二式。有限个小次数可吸收到统一指数。

由此，若能证明所有这些交错群 Cayley 图有统一多项式长度的奇圈，原猜想即成立。
`extract_involution` 在原生成集的词度量中形式化了第二式的归一化、
投影生成、单位元分支以及奇圈提升。`extract_at_index` 证明从任意原生成集出发，
只要给出 {+1,−1}×G 的嵌入，便可以按其像的实际指数直接应用这个提升。
四点子群的识别及奇围长的双向整体归约在此处以书面推导给出。
-/

namespace BabaiSeressOddGirth

open BabaiSeressDiameterTransfer

variable {G H : Type*} [Group G] [Group H]

/-- On a symmetric identity-free Cayley graph the shortest odd identity word
has the same length as the shortest odd cycle. -/
def OddRelationBound (G : Type*) [Group G] (Q : ℕ) : Prop :=
  ∀ T : Set G, Subgroup.closure T = ⊤ → (∀ g ∈ T, g⁻¹ ∈ T) → 1 ∉ T →
    ∃ w : List G, (∀ g ∈ w, g ∈ T) ∧ w.prod = 1 ∧ Odd w.length ∧ w.length ≤ Q

private theorem negative_letter {W : Set (ℤˣ × G)} (gen : Subgroup.closure W = ⊤) :
    ∃ r ∈ W, r.1 = -1 := by
  by_contra! none
  have sub : Subgroup.closure W ≤ (MonoidHom.fst ℤˣ G).ker := by
    apply (Subgroup.closure_le _).mpr
    intro w hw
    exact (Int.units_eq_one_or w.1).resolve_right (none w hw)
  have inW : ((-1, 1) : ℤˣ × G) ∈ Subgroup.closure W := by simp [gen]
  have bad : (-1 : ℤˣ) = 1 := sub inW
  norm_num at bad

private theorem lift_word {S : Set H} (F : ℤˣ × G →* H) (L : ℕ) (w : List G)
    (letters : ∀ g ∈ w, Short S L (F (-1,g))) :
    Short S (w.length * L) (F ((-1 : ℤˣ)^w.length, w.prod)) := by
  induction w with
  | nil =>
    intro x
    simp [show F (1,1) = 1 from F.map_one]
  | cons a w ih =>
    have h := short_mul (letters a (by simp)) (ih (fun g hg => letters g (by simp [hg])))
    rw [← map_mul] at h
    simpa [List.length_cons, pow_succ', Nat.succ_mul, Nat.add_comm, Prod.mk_mul_mk] using h

/-- The odd relation on the second factor isolates the prescribed involution in
the first factor. Every length is measured in the original graph on `H`. -/
theorem extract_involution {S : Set H} {W : Set (ℤˣ × G)} (F : ℤˣ × G →* H)
    (gen : Subgroup.closure W = ⊤) {L Q : ℕ}
    (lengths : ∀ w ∈ W, Short S L (F w)) (pos : 1 ≤ Q)
    (oddBound : OddRelationBound G Q) :
    Short S (Q * (2*L)) (F (-1,1)) := by
  obtain ⟨r, hr, mark⟩ := negative_letter gen
  let T : Set G := {g | Short S (2*L) (F (-1,g))}
  have rr : (-1,r.2) = r := Prod.ext mark.symm rfl
  have rt : r.2 ∈ T := by
    change Short S _ _
    rw [rr]
    exact short_mono (by omega) (lengths r hr)
  have Tgen : Subgroup.closure T = ⊤ := by
    have sub : Subgroup.closure W ≤ (Subgroup.closure T).comap (MonoidHom.snd ℤˣ G) := by
      apply (Subgroup.closure_le _).mpr
      intro w hw
      change w.2 ∈ Subgroup.closure T
      rcases Int.units_eq_one_or w.1 with plus | minus
      · have combined : w.2 * r.2 ∈ T := by
          have e : (-1, w.2*r.2) = w*r := Prod.ext (by simp [plus,mark]) rfl
          change Short S _ _
          rw [e, map_mul, two_mul]
          exact short_mul (lengths w hw) (lengths r hr)
        simpa using (Subgroup.closure T).mul_mem (Subgroup.subset_closure combined)
          ((Subgroup.closure T).inv_mem (Subgroup.subset_closure rt))
      · apply Subgroup.subset_closure
        change Short S _ _
        rw [show (-1,w.2) = w from Prod.ext minus.symm rfl]
        exact short_mono (by omega) (lengths w hw)
    apply top_unique
    intro y _
    exact sub (show ((1,y) : ℤˣ × G) ∈ Subgroup.closure W by simp [gen])
  have sym (g : G) (hg : g ∈ T) : g⁻¹ ∈ T := by
    have e : ((-1,g) : ℤˣ × G)⁻¹ = (-1,g⁻¹) := Prod.ext (by simp) rfl
    change Short S _ _
    rw [← e, map_inv]
    exact short_inv hg
  by_cases identity : 1 ∈ T
  · exact short_mono (Nat.le_mul_of_pos_left _ pos) identity
  · obtain ⟨w, letters, rel, odd, budget⟩ := oddBound T Tgen sym identity
    have h := lift_word F (2*L) w letters
    rw [rel, odd.neg_one_pow] at h
    exact short_mono (Nat.mul_le_mul_right _ budget) h

open scoped Pointwise

/-- Schreier generators of a subgroup of index `I` cost at most `2*I-1`
letters in the given, possibly nonsymmetric, original generating set. -/
theorem short_subgroup_generators [Finite H] {S : Set H} (gen : Subgroup.closure S = ⊤)
    (U : Subgroup H) :
    Subgroup.closure {u : U | Short S (2*U.index-1) (u : H)} = ⊤ := by
  classical
  let _ := Fintype.ofFinite (H ⧸ U)
  have card : Fintype.card (H ⧸ U) = U.index := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have pos : 0 < U.index := card ▸ Fintype.card_pos
  have representatives (q : H ⧸ U) :
      ∃ h : H, Short S (U.index-1) h ∧ (h : H ⧸ U) = q := by
    induction q using QuotientGroup.induction_on with
    | H x =>
      obtain ⟨h, hh, eq⟩ := short_transporter_pred gen ((1 : H) : H ⧸ U) x
      rw [card] at hh
      exact ⟨h, hh, by simpa [smul_eq_mul] using eq⟩
  let base : H ⧸ U := ((1 : H) : H ⧸ U)
  let f (q : H ⧸ U) : H := if q = base then 1 else (representatives q).choose
  have sectionEq (q : H ⧸ U) : (f q : H ⧸ U) = q := by
    dsimp [f]; split
    · exact ‹q = base›.symm
    · exact (representatives q).choose_spec.2
  have costs (q : H ⧸ U) : Short S (U.index-1) (f q) := by
    dsimp [f]; split
    · intro x; simp
    · exact (representatives q).choose_spec.1
  let e := QuotientGroup.quotientRightRelEquivQuotientLeftRel U
  let t (v : Quotient (QuotientGroup.rightRel U)) := (f (e v))⁻¹
  have ht : Subgroup.IsComplement U (Set.range t) := by
    apply Subgroup.isComplement_range_right
    intro v
    apply e.injective
    change (QuotientGroup.mk (((f (e v))⁻¹)⁻¹) : H ⧸ U) = e v
    rw [inv_inv]
    exact sectionEq (e v)
  have ht1 : 1 ∈ Set.range t := by
    refine ⟨e.symm base, ?_⟩
    simp [t, f]
  have costR (r : H) (hr : r ∈ Set.range t) : Short S (U.index-1) r := by
    obtain ⟨v, rfl⟩ := hr
    exact short_inv (costs (e v))
  apply top_unique
  rw [← Subgroup.closure_mul_image_eq_top ht ht1 gen, Subgroup.closure_le]
  rintro _ ⟨_, ⟨r, hr, s, hs, rfl⟩, rfl⟩
  apply Subgroup.subset_closure
  change Short S (2*U.index-1) _
  exact short_mono (by omega)
    (short_mul (short_mul (costR r hr) (short_generator hs))
      (short_inv (costR _ (ht.toRightFun (r*s)).property)))

/-- A polynomial odd-relation bound in the second factor isolates the central
involution at a cost proportional to subgroup index, starting with any generating set. -/
theorem extract_at_index [Finite H] {S : Set H} (gen : Subgroup.closure S = ⊤)
    (F : ℤˣ × G →* H) (inj : Function.Injective F) {Q : ℕ}
    (pos : 1 ≤ Q) (oddBound : OddRelationBound G Q) :
    Short S (Q * (4*F.range.index-2)) (F (-1,1)) := by
  classical
  let e := MonoidHom.ofInjective inj
  let T : Set F.range := {u | Short S (2*F.range.index-1) (u : H)}
  have genT : Subgroup.closure T = ⊤ := short_subgroup_generators gen _
  have genW : Subgroup.closure (e.symm '' T) = ⊤ := by
    change Subgroup.closure ((e.symm : F.range →* ℤˣ × G) '' T) = ⊤
    rw [← MonoidHom.map_closure, genT]
    exact Subgroup.map_top_of_surjective _ e.symm.surjective
  have raw := extract_involution F genW (L := 2*F.range.index-1) (by
    rintro _ ⟨u, hu, rfl⟩
    simpa [e] using (show Short S (2*F.range.index-1) (u : H) from hu)) pos oddBound
  rwa [show 2*(2*F.range.index-1) = 4*F.range.index-2 by omega] at raw

end BabaiSeressOddGirth

#print axioms BabaiSeressOddGirth.extract_involution
#print axioms BabaiSeressOddGirth.extract_at_index
