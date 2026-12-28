import BabaiSeressOddGirth

/-!
# 用余下 n 个点上的奇关系制造指定的双换位

以下嵌入在四个指定点上实现单位元或双换位，同时在其余点上实现任意偶置换。
把两个这样的嵌入选成共用一个换位、另两个换位相交于一点，就能在原生成集
的词度量中取得一个三循环。

一个尚待推广到任意生成集的充分条件如下。对对称生成集 T，设 W 是所有长度
不超过 L 的奇词的值。在任一非平凡 A_n 共轭类 C 上，令 e(x) 为 x 与 W 的
最小 Hamming 距离（计点数）。如果 C 上的平均 e(x) 小于 0.21n，就能取一个
长度不超过 3L 的奇词，只移动少于 0.63n 个点。理由是 C 中有 x,y,xy 三者
同属 C；对它们同时均匀共轭，三个边缘均匀，故某次的误差和小于 0.63n。
分别取三个达到误差的奇词 a,b,c，则 abc⁻¹ 的支撑至多为上述误差和。若它
为单位元，已经取得奇关系；否则将它加进 T，应用小支撑直径定理，再把新字母
换回长至多 3L 的原词即可。因而若每个 T 都能在一个非平凡类上以多项式 L
达到此平均误差，就能得到普适多项式奇关系。一般情形的平均误差界尚未推出。
此段为书面推论。共轭类三元组见 Somlai、Xia、Zhou 对定理 1.3 的证明
https://arxiv.org/html/2610.01267v1#S3 。小支撑界见 Bamberg 等的定理 1.3
https://oro.open.ac.uk/38389/1/CayleyDiameterSym13.pdf 。
-/

namespace BabaiSeressFourPoints

open Equiv Equiv.Perm BabaiSeressOddGirth BabaiSeressDiameterTransfer

private def d : Perm (Fin 4) := swap 0 1 * swap 2 3

private theorem square : d*d = 1 := by decide

private def marker : ℤˣ →* Perm (Fin 4) where
  toFun z := if z = 1 then 1 else d
  map_one' := by simp
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;> simp [square]

private theorem marker_inj : Function.Injective marker := by
  rintro u v h
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
  all_goals first | rfl | exact (by decide : marker 1 ≠ marker (-1)) (by assumption) | contradiction

variable {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ}

private def block (e : (Fin 4 ⊕ Fin m) ≃ X) :
    ℤˣ × alternatingGroup (Fin m) →* alternatingGroup X :=
  let p := (sumCongrHom (Fin 4) (Fin m)).comp
    (marker.prodMap (alternatingGroup (Fin m)).subtype)
  let f := e.permCongrHom.toMonoidHom.comp p
  f.codRestrict _ (by
    rintro ⟨u,v⟩
    change sign (e.permCongr ((marker u).sumCongr (v : Perm (Fin m)))) = 1
    rw [sign_permCongr, sign_sumCongr, mem_alternatingGroup.mp v.property, mul_one]
    rcases Int.units_eq_one_or u with rfl | rfl <;> decide)

private theorem block_inj (e : (Fin 4 ⊕ Fin m) ≃ X) : Function.Injective (block e) := by
  intro u v h
  have pair := sumCongrHom_injective (e.permCongr.injective (Subtype.ext_iff.mp h))
  exact Prod.ext (marker_inj (congrArg Prod.fst pair)) (Subtype.ext (congrArg Prod.snd pair))

private theorem block_index (e : (Fin 4 ⊕ Fin m) ≃ X) (hm : 2 ≤ m) :
    (block e).range.index ≤ (4+m)^4 := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  have cardX : Fintype.card X = 4+m := by simpa using (Fintype.card_congr e).symm
  have groupSize : Nat.card (block e).range = m.factorial := by
    rw [← Nat.card_congr (MonoidHom.ofInjective (block_inj e)).toEquiv, Nat.card_prod,
      show Nat.card ℤˣ = 2 by rw [Nat.card_eq_fintype_card]; decide,
      two_mul_nat_card_alternatingGroup, Nat.card_perm, Nat.card_fin]
  have ambient : Nat.card (alternatingGroup X) ≤ (4+m).factorial := by
    have h := Fintype.card_le_of_injective ((alternatingGroup X).subtype) Subtype.val_injective
    simpa only [Nat.card_eq_fintype_card, Fintype.card_perm, cardX] using h
  have hidx := (block e).range.card_mul_index
  rw [groupSize] at hidx
  apply Nat.le_of_mul_le_mul_left _ m.factorial_pos
  calc
    _ = _ := hidx
    _ ≤ (4+m).factorial := ambient
    _ ≤ m.factorial * (4+m)^4 := by
      rw [Nat.add_comm 4 m]
      simp only [Nat.factorial_succ, pow_succ, pow_zero, one_mul]
      calc
        _ = m.factorial * (m+1) * (m+2) * (m+3) * (m+4) := by ring
        _ ≤ m.factorial * (m+4) * (m+4) * (m+4) * (m+4) := by gcongr <;> omega
        _ = _ := by ring

private theorem marker_short {S : Set (alternatingGroup X)} (gen : Subgroup.closure S = ⊤)
    (e : (Fin 4 ⊕ Fin m) ≃ X) (hm : 2 ≤ m) {Q : ℕ} (pos : 1 ≤ Q)
    (bound : OddRelationBound (alternatingGroup (Fin m)) Q) :
    Short S (Q * (4*(4+m)^4)) (block e (-1,1)) := by
  apply short_mono _ (extract_at_index gen (block e) (block_inj e) pos bound)
  apply Nat.mul_le_mul_left
  have := block_index e hm
  omega

private theorem marker_perm (e : (Fin 4 ⊕ Fin m) ≃ X) :
    ((block e (-1,1) : alternatingGroup X) : Perm X) =
      e.permCongr (d.sumCongr (1 : Perm (Fin m))) := by
  change e.permCongr ((marker (-1)).sumCongr _) = _
  rw [show marker (-1) = d by decide]
  rfl

/-- Relabel the four-point embedding twice in the original generating-set
metric. The two double transpositions multiply to a genuine three-cycle. -/
theorem short_cycle_from_odd_relations {S : Set (alternatingGroup X)}
    (gen : Subgroup.closure S = ⊤) (e : (Fin 4 ⊕ Fin m) ≃ X) (hm : 2 ≤ m)
    {Q : ℕ} (pos : 1 ≤ Q) (bound : OddRelationBound (alternatingGroup (Fin m)) Q) :
    ∃ c : alternatingGroup X, (c : Perm X).IsThreeCycle ∧ Short S (2*(Q*(4*(4+m)^4))) c := by
  let u := e (Sum.inl 3)
  let v := e (Sum.inr ⟨0, by omega⟩)
  let s := swap u v
  let p := block e (-1,1)
  let q := block (e.trans s) (-1,1)
  have pform := marker_perm e
  have qform := marker_perm (e.trans s)
  have conj : (q : Perm X) = s*(p : Perm X)*s := by
    rw [show (q : Perm X) = _ from qform, show (p : Perm X) = _ from pform]
    ext x
    rfl
  have invol : (p : Perm X)*(p : Perm X) = 1 := by
    change ((block e (-1,1) * block e (-1,1) : alternatingGroup X) : Perm X) = 1
    rw [← map_mul, show ((-1,1) : ℤˣ × alternatingGroup (Fin m))*(-1,1) = 1 from
      Prod.ext (by simp) (by simp), map_one]
    rfl
  have pu : (p : Perm X) u = e (Sum.inl 2) := by
    rw [pform]; change e ((d.sumCongr (1 : Perm (Fin m))) (e.symm (e _))) = _
    rw [e.symm_apply_apply]; rfl
  have pv : (p : Perm X) v = v := by
    rw [pform]; change e ((d.sumCongr (1 : Perm (Fin m))) (e.symm (e _))) = _
    rw [e.symm_apply_apply]; rfl
  refine ⟨p*q, ?_, ?_⟩
  · change ((p : Perm X)*(q : Perm X)).IsThreeCycle
    rw [conj, ← mul_assoc, ← mul_assoc, show s = swap u v from rfl,
      mul_swap_eq_swap_mul (p : Perm X),
      mul_assoc (swap ((p : Perm X) u) ((p : Perm X) v)) (p : Perm X) (p : Perm X),
      invol, mul_one, pu, pv,
      swap_comm (e (Sum.inl 2)) v, swap_comm u v]
    apply isThreeCycle_swap_mul_swap_same
    · intro h; cases e.injective h
    · intro h; cases e.injective h
    · intro h
      have eq : (2 : Fin 4) = 3 := Sum.inl.inj (e.injective h)
      exact (by decide : (2 : Fin 4) ≠ 3) eq
  · rw [two_mul]
    exact short_mul (marker_short gen e hm pos bound) (marker_short gen (e.trans s) hm pos bound)

/-- A uniform polynomial bound on odd relation length implies the original
quantity, with a single exponent covering every degree including zero. -/
theorem conjecture_of_polynomial_odd_relations
    (oddBound : ∃ d : ℕ, ∀ m : ℕ, 5 ≤ m → OddRelationBound (alternatingGroup (Fin m)) (m^d)) :
    type_of% @BabaiSeressConjectures.babai_seress_conjecture_alternating := by
  obtain ⟨d, bound⟩ := oddBound
  apply conjecture_iff_short_three_cycle.mpr
  refine ⟨d+8, fun n hn S gen => ?_⟩
  by_cases large : 9 ≤ n
  · let m := n-4
    have eq : 4+m = n := by dsimp [m]; omega
    have em : 5 ≤ m := by dsimp [m]; omega
    let e : (Fin 4 ⊕ Fin m) ≃ Fin n := finSumFinEquiv.trans (finCongr eq)
    obtain ⟨c, hc, cost⟩ := short_cycle_from_odd_relations gen e (by omega)
      (Nat.pow_pos (by omega : 0 < m)) (bound m em)
    refine ⟨c, hc, short_mono ?_ cost⟩
    rw [eq, pow_add]
    have md : m^d ≤ n^d := Nat.pow_le_pow_left (by omega) d
    calc
      _ ≤ 2*(n^d*(4*n^4)) := by gcongr
      _ = n^d * (8*n^4) := by ring
      _ ≤ n^d * (n^4*n^4) := by
        have h4 : n ≤ n^4 := by
          simpa using Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 1 ≤ 4)
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ring
  · let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    let k : Fin n := ⟨2, by omega⟩
    have hc := isThreeCycle_swap_mul_swap_same (show i ≠ j by simp [i,j])
      (show i ≠ k by simp [i,k]) (show j ≠ k by simp [j,k])
    let c : alternatingGroup (Fin n) := ⟨_, hc.mem_alternatingGroup⟩
    obtain ⟨u, hu, he⟩ := short_transporter gen (1 : alternatingGroup (Fin n)) c
    have uc : u = c := by simpa [smul_eq_mul] using he
    subst u
    refine ⟨c, hc, short_mono ?_ hu⟩
    have few := Fintype.card_le_of_injective ((alternatingGroup (Fin n)).subtype) Subtype.val_injective
    rw [Fintype.card_perm, Fintype.card_fin] at few
    have hn8 : n ≤ 8 := by omega
    have fac : n.factorial ≤ n^8 := by interval_cases n <;> decide
    exact few.trans (fac.trans (Nat.pow_le_pow_right (by omega) (by omega)))

open BabaiSeressConjectures

private theorem word_from_diameter {G : Type*} [Group G] [Fintype G] (T : Set G)
    (gen : Subgroup.closure T = ⊤) (sym : ∀ s ∈ T, s⁻¹ ∈ T) (g : G) :
    ∃ w : List G, (∀ s ∈ w, s ∈ T) ∧ w.prod = g ∧ w.length ≤ groupDiam G := by
  have reach : (cayleyGraph T).Connected := by
    refine (cayleyGraph T).connected_iff.mpr ⟨?_, inferInstance⟩
    intro x y
    obtain ⟨h, hh, equ⟩ := short_transporter gen (1 : G) (x⁻¹*y)
    have he : h = x⁻¹*y := by simpa [smul_eq_mul] using equ
    have finiteDist : (cayleyGraph T).edist x y ≤ Fintype.card G := by simpa [he] using hh x
    exact SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) finiteDist)
  have diameter : (cayleyGraph T).diam ≤ groupDiam G := by
    have ball := (Set.finite_range (fun S : Set G => (cayleyGraph S).diam)).bddAbove
    unfold groupDiam
    apply le_csSup
    · apply ball.mono
      rintro _ ⟨A, _, rfl⟩
      exact ⟨A, rfl⟩
    · exact ⟨T, gen, rfl⟩
  have liftWalk {x y : G} (p : (cayleyGraph T).Walk x y) :
      ∃ w : List G, (∀ s ∈ w, s ∈ T) ∧ w.prod = x⁻¹*y ∧ w.length = p.length := by
    induction p with
    | nil => exact ⟨[], by simp, by simp, rfl⟩
    | @cons x y z edge path ih =>
      obtain ⟨w, hw, prod, len⟩ := ih
      have inT : x⁻¹*y ∈ T := by
        rw [cayleyGraph, SimpleGraph.fromRel_adj] at edge
        rcases edge.2 with a | b
        · exact a
        · simpa using sym _ b
      exact ⟨(x⁻¹*y)::w, by simpa using And.intro inT hw,
        by simp [prod, mul_assoc], by simp [len]⟩
  obtain ⟨p, hp⟩ := reach.exists_walk_length_eq_dist 1 g
  obtain ⟨w, hw, wp, len⟩ := liftWalk p
  exact ⟨w, hw, by simpa using wp, (len.trans hp) ▸
    (SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp reach)).trans diameter⟩

private def pairs {G : Type*} [Group G] (T : Set G) : Set G :=
  {c | ∃ a ∈ T, ∃ b ∈ T, a*b = c}

private theorem paired_mem {G : Type*} [Group G] (T : Set G) :
    ∀ (w : List G), Even w.length → (∀ s ∈ w, s ∈ T) → w.prod ∈ Subgroup.closure (pairs T)
  | [], _, _ => (Subgroup.closure _).one_mem
  | [_], he, _ => by simp at he
  | a::b::w, he, hw => by
    have hab : a*b ∈ pairs T := ⟨a, hw _ (by simp), b, hw _ (by simp), rfl⟩
    have par : Even w.length := by
      simp only [List.length_cons, Nat.even_iff] at he ⊢
      omega
    have tail := paired_mem T w par (fun s hs => hw s (by simp [hs]))
    simpa [mul_assoc] using (Subgroup.closure _).mul_mem (Subgroup.subset_closure hab) tail

private theorem expand_pairs {G : Type*} [Group G] (T : Set G) (w : List G)
    (allowed : ∀ s ∈ w, s ∈ pairs T) :
    ∃ v : List G, (∀ s ∈ v, s ∈ T) ∧ v.prod = w.prod ∧ v.length = 2*w.length := by
  induction w with
  | nil => exact ⟨[], by simp, rfl, rfl⟩
  | cons s w ih =>
    obtain ⟨a, ha, b, hb, rfl⟩ := allowed s (by simp)
    obtain ⟨v, hv, vp, vl⟩ := ih (fun x hx => allowed x (by simp [hx]))
    refine ⟨a::b::v, by simpa using And.intro ha (And.intro hb hv),
      by simp [vp, mul_assoc], by simp [vl, Nat.mul_succ]⟩

/-- Double every letter by working in the two-step alphabet, which still
generates `A_n` because every three-cycle is a square. -/
theorem polynomial_odd_relations_iff_conjecture :
    (∃ d : ℕ, ∀ m : ℕ, 5 ≤ m → OddRelationBound (alternatingGroup (Fin m)) (m^d)) ↔
      (type_of% @BabaiSeressConjectures.babai_seress_conjecture_alternating) := by
  refine ⟨conjecture_of_polynomial_odd_relations, ?_⟩
  rintro ⟨d, diam⟩
  refine ⟨d+2, fun m hm T gen sym _ => ?_⟩
  let U := pairs T
  have genU : Subgroup.closure U = ⊤ := by
    apply top_unique
    rw [← alternatingGroup.closure_isThreeCycles_eq_top, Subgroup.closure_le]
    intro g hg
    obtain ⟨w, hw, wp, _⟩ := word_from_diameter T gen sym g⁻¹
    have mem := paired_mem T (w++w) (by simp [Even.add_self]) (by simpa using hw)
    have ord := (show (g : Perm (Fin m)).IsThreeCycle from hg).orderOf
    have cube : g^3 = 1 := by
      apply Subtype.ext
      exact ord ▸ pow_orderOf_eq_one (g : Perm (Fin m))
    have squareInv : g⁻¹*g⁻¹ = g := by
      have h : g*g*g = 1 := by simpa [pow_succ] using cube
      rw [← mul_inv_rev, mul_eq_one_iff_eq_inv.mp h, inv_inv]
    simpa [wp, squareInv] using mem
  have symU : ∀ s ∈ U, s⁻¹ ∈ U := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨b⁻¹, sym _ hb, a⁻¹, sym _ ha, (mul_inv_rev ..).symm⟩
  have nonemptyT : T.Nonempty := by
    by_contra empty
    have hT : T = ∅ := Set.not_nonempty_iff_eq_empty.mp empty
    have deg : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
    have large : 2 ≤ Fintype.card (alternatingGroup (Fin m)) := by
      rw [card_alternatingGroup, Fintype.card_fin]
      have := Nat.factorial_le (show 5 ≤ m by omega)
      norm_num at this
      omega
    have : Nontrivial (alternatingGroup (Fin m)) := Fintype.one_lt_card_iff_nontrivial.mp large
    simp [hT] at gen
  obtain ⟨s, hs⟩ := nonemptyT
  obtain ⟨w, hw, wp, wl⟩ := word_from_diameter U genU symU s⁻¹
  obtain ⟨v, hv, vp, vl⟩ := expand_pairs T w hw
  refine ⟨s::v, by simpa using And.intro hs hv, by simp [vp, wp],
    ⟨w.length, by simp [vl]⟩, ?_⟩
  have H : groupDiam (alternatingGroup (Fin m)) ≤ m^d := by exact_mod_cast diam m
  have dd := wl.trans H
  have ppos : 1 ≤ m^d := Nat.pow_pos (by omega)
  have three : 3 ≤ m^2 := by nlinarith
  rw [List.length_cons, vl, pow_add]
  calc
    _ ≤ m^d*3 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ three

end BabaiSeressFourPoints

#print axioms BabaiSeressFourPoints.short_cycle_from_odd_relations
#print axioms BabaiSeressFourPoints.conjecture_of_polynomial_odd_relations
#print axioms BabaiSeressFourPoints.polynomial_odd_relations_iff_conjecture
