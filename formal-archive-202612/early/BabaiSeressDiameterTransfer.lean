import FormalConjectures.Wikipedia.DiameterSimpleFiniteGroups

/-!
# 交错群中短三循环与原 Cayley 图直径的等价性

若新生成元都是两个长度至多 L 的原词的交换子，每条新边可以用至多
4L 条原边替代。这里直接使用题库的无向图和直径定义。

`conjecture_iff_short_three_cycle` 证明原猜想等价于：存在统一的 D，对每个
n ≥ 5 及每个生成集，都有一个原字长至多 n^D 的三循环。对给定的三循环，
三元组作用图的简单路径给出长至多 n^3 的共轭元，故可写出全体三循环。
任意非恒等偶置换都可通过左乘一个三循环严格缩小支撑，不超过 n 步即可写完。
所得显式直径上界为 n(K+2n^3)，其中 K 是最初那个三循环的字长。

`commutator_of_single_intersection` 给出一个具体见证。当 p、q 的支撑只在 z 相交，
pqp⁻¹q⁻¹ 就是作用在 z、p(z)、q(z) 上的三循环。找出对所有生成集适用的
多项式长度见证仍是开放步骤。
-/

namespace BabaiSeressDiameterTransfer

open BabaiSeressConjectures

variable {G : Type*} [Group G] {S T : Set G} {a b : G} {K L : ℕ}

/-- A right multiplication can be implemented in the upstream undirected graph
with cost at most `K` from every starting vertex. -/
def Short (S : Set G) (K : ℕ) (a : G) : Prop :=
  ∀ x, (cayleyGraph S).edist x (x * a) ≤ K

theorem short_generator (ha : a ∈ S) : Short S 1 a := by
  intro x
  rw [Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq]
  by_cases eq : x = x * a
  · exact Or.inr eq
  · apply Or.inl
    rw [cayleyGraph, SimpleGraph.fromRel_adj]
    exact ⟨eq, Or.inl (by simpa using ha)⟩

theorem short_inv (ha : Short S K a) : Short S K a⁻¹ := by
  intro x
  rw [SimpleGraph.edist_comm]
  simpa [mul_assoc] using ha (x*a⁻¹)

theorem short_mul (ha : Short S K a) (hb : Short S L b) : Short S (K+L) (a*b) := by
  intro x
  rw [← mul_assoc, Nat.cast_add]
  exact SimpleGraph.edist_triangle.trans (add_le_add (ha x) (hb (x*a)))

theorem short_commutator (ha : Short S L a) (hb : Short S L b) :
    Short S (4*L) (a⁻¹*b⁻¹*a*b) := by
  rw [show 4*L = L+L+L+L by omega]
  exact short_mul (short_mul (short_mul (short_inv ha) (short_inv hb)) ha) hb

private theorem connected (gen : Subgroup.closure T = ⊤) : (cayleyGraph T).Connected := by
  refine (cayleyGraph T).connected_iff.mpr ⟨?_, inferInstance⟩
  intro u v
  have mem : u⁻¹*v ∈ Subgroup.closure T := by simp [gen]
  have allReach : ∀ g ∈ Subgroup.closure T, ∀ x, (cayleyGraph T).Reachable x (x*g) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      intro x
      apply SimpleGraph.reachable_of_edist_ne_top
      exact ne_top_of_le_ne_top (ENat.natCast_ne_top 1) (short_generator hg x)
    | one => intro x; simp
    | mul a b _ _ ha hb => intro x; simpa [mul_assoc] using (ha x).trans (hb (x*a))
    | inv a _ ha => intro x; simpa [mul_assoc] using (ha (x*a⁻¹)).symm
  simpa using allReach _ mem u

theorem diameter_transfer [Finite G] (gen : Subgroup.closure T = ⊤)
    (letters : ∀ g ∈ T, Short S K g) :
    (cayleyGraph S).diam ≤ K * (cayleyGraph T).diam := by
  have edge {x y : G} (h : (cayleyGraph T).Adj x y) : (cayleyGraph S).edist x y ≤ K := by
    rw [cayleyGraph, SimpleGraph.fromRel_adj] at h
    rcases h.2 with h | h
    · simpa using letters _ h x
    · rw [SimpleGraph.edist_comm]; simpa using letters _ h y
  have walks {x y : G} (w : (cayleyGraph T).Walk x y) :
      (cayleyGraph S).edist x y ≤ (K * w.length : ℕ) := by
    induction w with
    | nil => simp
    | cons e w ih =>
      rw [SimpleGraph.Walk.length_cons, Nat.mul_succ, Nat.cast_add, add_comm]
      exact SimpleGraph.edist_triangle.trans (add_le_add (edge e) ih)
  have conn := connected gen
  have ed : (cayleyGraph S).ediam ≤ (K * (cayleyGraph T).diam : ℕ) := by
    apply SimpleGraph.ediam_le_of_edist_le
    intro x y
    obtain ⟨w, hw⟩ := conn.exists_walk_length_eq_dist x y
    apply (walks w).trans
    exact_mod_cast Nat.mul_le_mul_left K (hw ▸
      SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp conn))
  simpa [SimpleGraph.diam] using ENat.toNat_le_toNat ed (ENat.natCast_ne_top _)

/-- Transfer a bound for generating sets of commutators sharing a single anchor. -/
theorem anchored_diameter [Finite G] (g : G) (hg : Short S L g)
    (gen : Subgroup.closure T = ⊤)
    (repr : ∀ c ∈ T, ∃ h, Short S L h ∧ c = g⁻¹*h⁻¹*g*h) :
    (cayleyGraph S).diam ≤ (4*L) * (cayleyGraph T).diam := by
  apply diameter_transfer gen
  intro c hc
  obtain ⟨h, hh, rfl⟩ := repr c hc
  exact short_commutator hg hh

theorem short_mono {J : ℕ} (h : K ≤ J) (ha : Short S K a) : Short S J a :=
  fun x => (ha x).trans (by exact_mod_cast h)

/-- A shortest path in the finite action graph gives a transporter in the original alphabet. -/
theorem short_transporter_pred {X : Type*} [Fintype X] [MulAction G X]
    (gen : Subgroup.closure S = ⊤) (x : X) (u : G) :
    ∃ g, Short S (Fintype.card X - 1) g ∧ g • x = u • x := by
  classical
  let Γ := SimpleGraph.fromRel (fun a b : X => ∃ s ∈ S, s • a = b)
  have reachable : ∀ v ∈ Subgroup.closure S, ∀ z, Γ.Reachable z (v • z) := by
    intro v hv
    induction hv using Subgroup.closure_induction with
    | mem v hv =>
      intro z
      by_cases eq : z = v • z
      · rw [← eq]
      · apply SimpleGraph.Adj.reachable
        rw [show Γ = _ from rfl, SimpleGraph.fromRel_adj]
        exact ⟨eq, Or.inl ⟨v, hv, rfl⟩⟩
    | one => intro z; simp
    | mul a b _ _ ha hb => intro z; simpa [mul_smul] using (hb z).trans (ha (b • z))
    | inv v _ hv => intro z; simpa using (hv (v⁻¹ • z)).symm
  have edge {y z : X} (e : Γ.Adj y z) : ∃ g, Short S 1 g ∧ g • y = z := by
    change (SimpleGraph.fromRel _).Adj y z at e
    rw [SimpleGraph.fromRel_adj] at e
    rcases e.2 with ⟨g, hg, he⟩ | ⟨g, hg, he⟩
    · exact ⟨g, short_generator hg, he⟩
    · exact ⟨g⁻¹, short_inv (short_generator hg), by rw [← he, inv_smul_smul]⟩
  have liftWalk {y z : X} (w : Γ.Walk y z) : ∃ g, Short S w.length g ∧ g • y = z := by
    induction w with
    | nil => exact ⟨1, fun a => by simp, one_smul ..⟩
    | cons e w ih =>
      obtain ⟨a, ha, he⟩ := edge e
      obtain ⟨b, hb, hf⟩ := ih
      exact ⟨b*a, short_mul hb ha, by rw [mul_smul, he, hf]⟩
  obtain ⟨w⟩ := reachable u (by simp [gen]) x
  obtain ⟨g, hg, he⟩ := liftWalk w.toPath.val
  have hlen := w.toPath.property.length_lt
  exact ⟨g, short_mono (by omega) hg, he⟩

theorem short_transporter {X : Type*} [Fintype X] [MulAction G X]
    (gen : Subgroup.closure S = ⊤) (x : X) (u : G) :
    ∃ g, Short S (Fintype.card X) g ∧ g • x = u • x := by
  obtain ⟨g, hg, hx⟩ := short_transporter_pred gen x u
  exact ⟨g, short_mono (Nat.sub_le ..) hg, hx⟩

section Alternating

open Equiv Equiv.Perm

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem conjugate_of_agree {p : Perm X} (hp : p.IsThreeCycle)
    {x : X} (hx : x ∈ p.support) {a b : Perm X}
    (ex : a x = b x) (ey : a (p x) = b (p x)) (ez : a (p (p x)) = b (p (p x))) :
    a*p*a⁻¹ = b*p*b⁻¹ := by
  have shape := hp.eq_swap_mul_swap_iff_mem_support.mpr hx
  have form (f : Perm X) (u v w : X) :
      f*(swap u v*swap v w)*f⁻¹ = swap (f u) (f v)*swap (f v) (f w) := by
    calc
      _ = (f*swap u v*f⁻¹)*(f*swap v w*f⁻¹) := by group
      _ = _ := by rw [mul_swap_eq_swap_mul f u v, mul_swap_eq_swap_mul f v w]; simp [mul_assoc]
  calc
    _ = a*(swap x (p x)*swap (p x) (p (p x)))*a⁻¹ := congrArg (fun t => a*t*a⁻¹) shape
    _ = b*(swap x (p x)*swap (p x) (p (p x)))*b⁻¹ := by
      rw [form, form, ex, ey, ez]
    _ = _ := congrArg (fun t => b*t*b⁻¹) shape.symm

/-- In degree at least five every three-cycle costs at most `K + 2*n^3`
once one three-cycle of cost `K` is known. -/
theorem all_three_cycles_short {S : Set (alternatingGroup X)} (gen : Subgroup.closure S = ⊤)
    (h5 : 5 ≤ Fintype.card X) {c : alternatingGroup X} (hc : (c : Perm X).IsThreeCycle)
    (cost : Short S K c) (d : alternatingGroup X) (hd : (d : Perm X).IsThreeCycle) :
    Short S (K + 2 * Fintype.card X ^ 3) d := by
  obtain ⟨b, hconj⟩ := isConj_iff.mp
    (alternatingGroup.isThreeCycle_isConj (by simpa using h5) hc hd)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (c : Perm X).support.card by rw [hc.card_support]; decide)
  let t : X × X × X := (x, (c : Perm X) x, (c : Perm X) ((c : Perm X) x))
  obtain ⟨a, ha, hits⟩ := short_transporter gen t b
  have agree : a*c*a⁻¹ = b*c*b⁻¹ := by
    apply Subtype.ext
    exact conjugate_of_agree hc hx (congrArg Prod.fst hits)
      (congrArg (fun s => s.2.1) hits) (congrArg (fun s => s.2.2) hits)
  have bound : Fintype.card (X × X × X) = Fintype.card X ^ 3 := by
    simp [pow_succ, Nat.mul_assoc]
  rw [bound] at ha
  rw [← hconj, ← agree, show K + 2 * Fintype.card X ^ 3 =
    Fintype.card X ^ 3 + K + Fintype.card X ^ 3 by omega]
  exact short_mul (short_mul ha cost) (short_inv ha)

/-- Multiplying on the left by a three-cycle can fix one more point of every
nonidentity even permutation while preserving all its old fixed points. -/
private theorem reduceSupport (a : alternatingGroup X) (ne : a ≠ 1) :
    ∃ d : alternatingGroup X, (d : Perm X).IsThreeCycle ∧
      ((d*a : alternatingGroup X) : Perm X).support.card < (a : Perm X).support.card := by
  let p : Perm X := a
  have pn : p ≠ 1 := fun e => ne (Subtype.ext e)
  have three : 2 < p.support.card := by
    have two := two_le_card_support_of_ne_one pn
    by_contra! small
    have sw := card_support_eq_two.mp (show p.support.card = 2 by omega)
    have sign1 : sign p = 1 := mem_alternatingGroup.mp a.property
    have bad : (-1 : ℤˣ) = 1 := sw.sign_eq.symm.trans sign1
    norm_num at bad
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < p.support.card by omega)
  let y := p x
  have yx : y ≠ x := mem_support.mp hx
  have hy : y ∈ p.support := p.apply_mem_support.mpr hx
  have less : ({x,y} : Finset X).card < p.support.card := by
    rw [Finset.card_pair yx.symm]
    exact three
  obtain ⟨z, hz, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card less
  have zx : z ≠ x := fun e => hout (by simp [e])
  have zy : z ≠ y := fun e => hout (by simp [e])
  let q := swap x y * swap x z
  have cycle : q.IsThreeCycle := isThreeCycle_swap_mul_swap_same yx.symm zx.symm zy.symm
  refine ⟨⟨q, cycle.mem_alternatingGroup⟩, cycle, ?_⟩
  change (q*p).support.card < p.support.card
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  have fixed : (q*p) x = x := by
    change (swap x y) ((swap x z) y) = x
    rw [swap_apply_of_ne_of_ne yx zy.symm, swap_apply_right]
  refine ⟨?_, fun e => (mem_support.mp (e ▸ hx)) fixed⟩
  intro v hv
  by_contra! out
  have pv : p v = v := not_ne_iff.mp (mt mem_support.mpr out)
  have vx : v ≠ x := fun e => out (e ▸ hx)
  have vy : v ≠ y := fun e => out (e ▸ hy)
  have vz : v ≠ z := fun e => out (e ▸ hz)
  exact mem_support.mp hv (by simp [q, mul_apply, pv, swap_apply_of_ne_of_ne vx vz,
    swap_apply_of_ne_of_ne vx vy])

theorem diameter_of_three_cycles_short {S : Set (alternatingGroup X)}
    (allShort : ∀ d : alternatingGroup X, (d : Perm X).IsThreeCycle → Short S L d) :
    (cayleyGraph S).diam ≤ Fintype.card X * L := by
  have bounded (a : alternatingGroup X) : Short S ((a : Perm X).support.card * L) a := by
    induction a using (measure (fun g : alternatingGroup X => (g : Perm X).support.card)).wf.induction with
    | h a ih =>
      by_cases e : a = 1
      · subst a; intro x; simp
      obtain ⟨d, hd, smaller⟩ := reduceSupport a e
      have tail := ih (d*a) smaller
      have undo := short_mul (short_inv (allShort d hd)) tail
      rw [inv_mul_cancel_left] at undo
      apply short_mono _ undo
      calc
        _ = (((d*a : alternatingGroup X) : Perm X).support.card + 1) * L := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        _ ≤ _ := Nat.mul_le_mul_right L smaller
  have ed : (cayleyGraph S).ediam ≤ (Fintype.card X * L : ℕ) := by
    apply SimpleGraph.ediam_le_of_edist_le
    intro x y
    have h := short_mono (Nat.mul_le_mul_right L (Finset.card_le_univ _)) (bounded (x⁻¹*y))
    simpa using h x
  simpa [SimpleGraph.diam] using ENat.toNat_le_toNat ed (ENat.natCast_ne_top _)

theorem diameter_of_one_short_three_cycle {S : Set (alternatingGroup X)}
    (gen : Subgroup.closure S = ⊤) (h5 : 5 ≤ Fintype.card X)
    {c : alternatingGroup X} (hc : (c : Perm X).IsThreeCycle) (cost : Short S K c) :
    (cayleyGraph S).diam ≤ Fintype.card X * (K + 2 * Fintype.card X ^ 3) :=
  diameter_of_three_cycles_short (all_three_cycles_short gen h5 hc cost)

/-- The commutator of permutations whose supports meet at `z` alone is the
three-cycle on `z`, `p z` and `q z`. -/
theorem commutator_of_single_intersection {p q : Perm X} (z : X)
    (inter : p.support ∩ q.support = {z}) :
    p*q*p⁻¹*q⁻¹ = swap (p z) z * swap (p z) (q z) := by
  have both : z ∈ p.support ∩ q.support := by simp [inter]
  have only {v : X} (hv : v ∈ p.support) (hw : v ∈ q.support) : v = z := by
    have i : v ∈ p.support ∩ q.support := Finset.mem_inter.mpr ⟨hv, hw⟩
    simpa [inter] using i
  have pz := (Finset.mem_inter.mp both).1
  have qu : q (p z) = p z := by
    by_contra ne
    exact mem_support.mp pz (only (p.apply_mem_support.mpr pz) (mem_support.mpr ne))
  let τ := swap z (p z)
  let r := τ * p
  have commute : Commute r q := by
    apply Equiv.Perm.Disjoint.commute
    apply disjoint_iff_eq_or_eq.mpr
    intro v
    by_cases fixed : r v = v
    · exact Or.inl fixed
    · apply Or.inr
      by_contra hq
      have e := ne_and_ne_of_swap_mul_apply_ne_self fixed
      exact e.2 (only (mem_support.mpr e.1) (mem_support.mpr hq))
  have factor : p = τ*r := (swap_mul_self_mul z (p z) p).symm
  have selfinv : τ⁻¹ = τ := swap_inv ..
  calc
    p*q*p⁻¹*q⁻¹ = (τ*r)*q*(τ*r)⁻¹*q⁻¹ := by rw [← factor]
    _ = τ*(r*q*r⁻¹)*τ⁻¹*q⁻¹ := by group
    _ = τ*q*τ*q⁻¹ := by rw [commute.eq, mul_assoc q r, mul_inv_cancel, mul_one, selfinv]
    _ = τ*(q*swap z (p z))*q⁻¹ := by rw [← mul_assoc]
    _ = swap (p z) z * swap (p z) (q z) := by
      rw [mul_swap_eq_swap_mul q, qu, mul_assoc, mul_assoc, mul_inv_cancel, mul_one,
        show τ = swap (p z) z from swap_comm .., swap_comm (q z) (p z)]

theorem diameter_of_single_intersection {S : Set (alternatingGroup X)}
    (gen : Subgroup.closure S = ⊤) (h5 : 5 ≤ Fintype.card X)
    {p q : alternatingGroup X} (hp : Short S K p) (hq : Short S L q) (z : X)
    (inter : (p : Perm X).support ∩ (q : Perm X).support = {z}) :
    (cayleyGraph S).diam ≤ Fintype.card X * ((K+L+K+L) + 2*Fintype.card X^3) := by
  apply diameter_of_one_short_three_cycle gen h5 _ (short_mul (short_mul (short_mul hp hq)
    (short_inv hp)) (short_inv hq))
  change ((p : Perm X)*(q : Perm X)*(p : Perm X)⁻¹*(q : Perm X)⁻¹).IsThreeCycle
  rw [commutator_of_single_intersection z inter]
  have both : z ∈ (p : Perm X).support ∩ (q : Perm X).support := by simp [inter]
  obtain ⟨pz, qz⟩ := Finset.mem_inter.mp both
  apply isThreeCycle_swap_mul_swap_same (mem_support.mp pz) _ (mem_support.mp qz).symm
  intro eq
  have a := (p : Perm X).apply_mem_support.mpr pz
  have b := (q : Perm X).apply_mem_support.mpr qz
  rw [← eq] at b
  have i := Finset.mem_inter.mpr ⟨a,b⟩
  rw [inter, Finset.mem_singleton] at i
  exact mem_support.mp pz i

end Alternating

private theorem generator_diam_le_card [Fintype G] (gen : Subgroup.closure S = ⊤) :
    (cayleyGraph S).diam ≤ Fintype.card G := by
  obtain ⟨x, y, eq⟩ := (cayleyGraph S).exists_dist_eq_diam
  obtain ⟨w, hw⟩ := (connected gen).exists_walk_length_eq_dist x y
  exact (hw.trans eq) ▸ (w.isPath_of_length_eq_dist hw).length_lt.le

private theorem uniform_diam [Fintype G] (M : ℕ)
    (bound : ∀ S : Set G, Subgroup.closure S = ⊤ → (cayleyGraph S).diam ≤ M) :
    groupDiam G ≤ M := by
  apply csSup_le
  · exact ⟨_, Set.univ, Subgroup.closure_univ, rfl⟩
  · rintro _ ⟨S, h, rfl⟩
    exact bound S h

private theorem generator_diam_le_groupDiam [Fintype G] (gen : Subgroup.closure S = ⊤) :
    (cayleyGraph S).diam ≤ groupDiam G := by
  apply le_csSup (a := (cayleyGraph S).diam)
  · refine ⟨Fintype.card G, ?_⟩
    rintro _ ⟨T, h, rfl⟩
    exact generator_diam_le_card h
  · exact ⟨S, gen, rfl⟩

/-- Equivalence with the exact real-valued upstream statement, including degrees zero to four.
`type_of%` reads only the proposition of the upstream conjecture. -/
theorem conjecture_iff_short_three_cycle :
    (type_of% @BabaiSeressConjectures.babai_seress_conjecture_alternating) ↔
      ∃ D : ℕ, ∀ n : ℕ, 5 ≤ n → ∀ S : Set (alternatingGroup (Fin n)),
        Subgroup.closure S = ⊤ → ∃ c : alternatingGroup (Fin n),
          (c : Equiv.Perm (Fin n)).IsThreeCycle ∧ Short S (n^D) c := by
  constructor
  · rintro ⟨D, bound⟩
    refine ⟨D, fun n hn S gen => ?_⟩
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    let e : Fin n := ⟨2, by omega⟩
    have hc := Equiv.Perm.isThreeCycle_swap_mul_swap_same
      (show a ≠ b by simp [a,b]) (show a ≠ e by simp [a,e]) (show b ≠ e by simp [b,e])
    refine ⟨⟨_, hc.mem_alternatingGroup⟩, hc, fun x => ?_⟩
    have H : groupDiam (alternatingGroup (Fin n)) ≤ n^D := by exact_mod_cast bound n
    have conn := connected gen
    rw [← (conn x _).coe_dist_eq_edist]
    exact_mod_cast (SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp conn)).trans
      ((generator_diam_le_groupDiam gen).trans H)
  · rintro ⟨D, witness⟩
    let E := max D 3
    refine ⟨E+3, fun n => ?_⟩
    suffices target : groupDiam (alternatingGroup (Fin n)) ≤ n^(E+3) by exact_mod_cast target
    by_cases zero : n = 0
    · subst n
      rw [groupDiam_fin_one]
      exact Nat.zero_le _
    have pos : 0 < n := by omega
    by_cases large : 5 ≤ n
    · apply uniform_diam
      intro S gen
      obtain ⟨c, hc, cost⟩ := witness n large S gen
      have bound := diameter_of_one_short_three_cycle gen (by simpa using large) hc cost
      rw [Fintype.card_fin] at bound
      have hD : n^D ≤ n^E := Nat.pow_le_pow_right pos (le_max_left ..)
      have h3 : n^3 ≤ n^E := Nat.pow_le_pow_right pos (le_max_right ..)
      have factor : 3 ≤ n^2 := by nlinarith
      calc
        _ ≤ n*(n^D + 2*n^3) := bound
        _ ≤ n*(3*n^E) := Nat.mul_le_mul_left n (by omega)
        _ ≤ n*(n^2*n^E) := Nat.mul_le_mul_left n (Nat.mul_le_mul_right _ factor)
        _ = n^(E+3) := by rw [pow_add]; ring
    · have small : n ≤ 4 := by omega
      have fac : n.factorial ≤ n^6 := by interval_cases n <;> decide
      have subgroupCard : Fintype.card (alternatingGroup (Fin n)) ≤
          Fintype.card (Equiv.Perm (Fin n)) :=
        Fintype.card_le_of_injective _ Subtype.val_injective
      rw [Fintype.card_perm, Fintype.card_fin] at subgroupCard
      exact (uniform_diam _ (fun _ h => generator_diam_le_card h)).trans
        (subgroupCard.trans (fac.trans (Nat.pow_le_pow_right pos (by dsimp [E]; omega))))

end BabaiSeressDiameterTransfer

#print axioms BabaiSeressDiameterTransfer.anchored_diameter
#print axioms BabaiSeressDiameterTransfer.diameter_of_one_short_three_cycle
#print axioms BabaiSeressDiameterTransfer.conjecture_iff_short_three_cycle
#print axioms BabaiSeressDiameterTransfer.diameter_of_single_intersection
