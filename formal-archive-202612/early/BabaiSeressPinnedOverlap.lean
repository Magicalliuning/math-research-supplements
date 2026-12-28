import BabaiSeressShortAverage
import BabaiSeressSupportReduction

/-!
# 固定两个点时的短词平均

三元组的搬运给出原生成集长度至多 `n^3` 的词，固定两个指定点并搬运第三点。
随后在余下点集上应用 `short_overlap`，每一步的代价都计入原生成集。
-/

namespace BabaiSeressPinnedOverlap

open Equiv Equiv.Perm Finset BabaiSeressDiameterTransfer BabaiSeressShortAverage
  BabaiSeressSupportReduction

variable {X : Type*} [Fintype X] [DecidableEq X] {S : Set (alternatingGroup X)}

private abbrev Rest (z y : X) := {x : X // x ∉ ({z,y} : Finset X)}

private theorem move_outside_pair (gen : Subgroup.closure S = ⊤)
    (hn : 5 ≤ Fintype.card X) (z y : X) (u v : Rest z y) :
    ∃ h : alternatingGroup X, Short S (Fintype.card X ^ 3) h ∧
      (h : Perm X) z = z ∧ (h : Perm X) y = y ∧ (h : Perm X) u = v := by
  classical
  by_cases same : (u : X) = v
  · exact ⟨1, fun x => by simp, rfl, rfl, same⟩
  have small : ({z,y,(u:X),(v:X)} : Finset X).card < (univ : Finset X).card := by
    simp only [card_univ]
    calc
      _ ≤ 4 := by
        grw [card_insert_le, card_insert_le, card_insert_le, card_singleton]
      _ < _ := by omega
  obtain ⟨w, _, hw⟩ := exists_mem_notMem_of_card_lt_card small
  simp only [mem_insert, mem_singleton, not_or] at hw
  have hu := u.property
  have hv := v.property
  simp only [mem_insert, mem_singleton, not_or] at hu hv
  let d : Perm X := swap (u:X) w * swap (u:X) (v:X)
  have even : d ∈ alternatingGroup X :=
    (isThreeCycle_swap_mul_swap_same (Ne.symm hw.2.2.1) same hw.2.2.2).mem_alternatingGroup
  have fixed {a : X} (au : a ≠ u) (av : a ≠ v) (aw : a ≠ w) : d a = a := by
    simp [d, mul_apply, swap_apply_of_ne_of_ne au av, swap_apply_of_ne_of_ne au aw]
  have du : d u = v := by
    simp [d, mul_apply, swap_apply_of_ne_of_ne (Ne.symm same) (Ne.symm hw.2.2.2)]
  let t : X × X × X := (z,y,u)
  obtain ⟨h, cost, hit⟩ := short_transporter gen t (⟨d,even⟩ : alternatingGroup X)
  have bound : Fintype.card (X × X × X) = Fintype.card X ^ 3 := by
    simp [pow_succ, Nat.mul_assoc]
  rw [bound] at cost
  exact ⟨h, cost, (congrArg Prod.fst hit).trans (fixed (Ne.symm hu.1) (Ne.symm hv.1) (Ne.symm hw.1)),
    (congrArg (fun s => s.2.1) hit).trans (fixed (Ne.symm hu.2) (Ne.symm hv.2) (Ne.symm hw.2.1)),
    (congrArg (fun s => s.2.2) hit).trans du⟩

private theorem pinned_overlap (gen : Subgroup.closure S = ⊤) (hn : 5 ≤ Fintype.card X)
    (z y : X) [Nonempty (Rest z y)] (A B : Finset (Rest z y)) :
    ∃ (h : alternatingGroup X) (g : Perm (Rest z y)),
      Short S (Fintype.card X^3 * (2 * Fintype.card (Rest z y)^3)) h ∧
      (h : Perm X) z = z ∧ (h : Perm X) y = y ∧
      (∀ x : Rest z y, (h : Perm X) x = (g x : X)) ∧
      Fintype.card (Rest z y) * (A.filter fun x => g x ∈ B).card ≤ A.card * B.card := by
  classical
  let W (i : ℕ) (g : Perm (Rest z y)) := ∃ h : alternatingGroup X, Short S i h ∧
    (h : Perm X) z = z ∧ (h : Perm X) y = y ∧ ∀ x : Rest z y, (h : Perm X) x = (g x : X)
  have one : W 0 1 := ⟨1, fun x => by simp, rfl, rfl, fun _ => rfl⟩
  have mul {i j g k} (hg : W i g) (hk : W j k) : W (i+j) (g*k) := by
    obtain ⟨a, ca, az, ay, ar⟩ := hg
    obtain ⟨b, cb, bz, by', br⟩ := hk
    exact ⟨a*b, short_mul ca cb, by change (a : Perm X) ((b : Perm X) z) = z; rwa [bz],
      by change (a : Perm X) ((b : Perm X) y) = y; rwa [by'],
      fun x => (congrArg (a : Perm X) (br x)).trans (ar (k x))⟩
  have move (u v : Rest z y) : ∃ g : Perm (Rest z y), W (Fintype.card X^3) g ∧ g • u = v := by
    obtain ⟨h, cost, hz, hy, hit⟩ := move_outside_pair gen hn z y u v
    have preserves (x : X) (hx : x ∉ ({z,y} : Finset X)) :
        (h : Perm X) x ∉ ({z,y} : Finset X) := by
      simp only [mem_insert, mem_singleton, not_or] at hx ⊢
      exact ⟨fun e => hx.1 ((h : Perm X).injective (e.trans hz.symm)),
        fun e => hx.2 ((h : Perm X).injective (e.trans hy.symm))⟩
    let g := (h : Perm X).subtypePermOfFintype preserves
    exact ⟨g, ⟨h, cost, hz, hy, fun _ => rfl⟩, Subtype.ext hit⟩
  obtain ⟨g, ⟨h, cost, hz, hy, agree⟩, bound⟩ := short_overlap one mul move A B
  exact ⟨h, g, cost, hz, hy, agree, bound⟩

theorem reduce_by_short_conjugation (gen : Subgroup.closure S = ⊤)
    (hn : 5 ≤ Fintype.card X) {K : ℕ} (p : alternatingGroup X) (hp : Short S K p)
    (a y : X) (ha : a ∈ (p : Perm X).support) (hy : y ∉ (p : Perm X).support) :
    ∃ (c : alternatingGroup X) (i : ℕ), c ≠ 1 ∧
      Short S (4*K + 4*(Fintype.card X^3*(2*Fintype.card X^3) + Fintype.card X^3)) c ∧
      (Fintype.card X-2)*i ≤ ((p : Perm X).support.card-2)*((p : Perm X).support.card-1) ∧
      (c : Perm X).support.card ≤ 3*(i+1) := by
  classical
  let U := (p : Perm X).support
  let P : Finset X := {a,y}
  have ay : a ≠ y := fun e => hy (e ▸ ha)
  have pc : P.card = 2 := card_pair ay
  have pa : (p : Perm X) a ≠ a := mem_support.mp ha
  obtain ⟨b, cb, ba, _, by'⟩ := move_outside_pair gen hn a a
    ⟨(p : Perm X) a, by simpa using pa⟩ ⟨y, by simpa using ay.symm⟩
  let V := U.map (b : Perm X).toEmbedding
  have av : a ∈ V := mem_map.mpr ⟨a, ha, ba⟩
  have yv : y ∈ V := mem_map.mpr ⟨(p : Perm X) a, (p : Perm X).apply_mem_support.mpr ha, by'⟩
  have rest : Fintype.card (Rest a y) = Fintype.card X - 2 := by
    rw [Fintype.card_subtype_compl (fun x => x ∈ P)]
    simp [pc]
  have : Nonempty (Rest a y) := Fintype.card_pos_iff.mp (by omega)
  let A := V.subtype (· ∉ P)
  let B := U.subtype (· ∉ P)
  have cardA : A.card = U.card - 2 := by
    have sub : P ⊆ V := by simpa [P, insert_subset_iff] using And.intro av yv
    change (V.subtype _).card = _
    rw [card_subtype, ← sdiff_eq_filter, card_sdiff_of_subset sub, pc, card_map]
  have cardB : B.card = U.card - 1 := by
    have eq : U.filter (· ∉ P) = U.erase a := by
      ext x
      simp only [mem_filter, mem_erase, P, mem_insert, mem_singleton, not_or]
      grind
    change (U.subtype _).card = _
    rw [card_subtype, eq, card_erase_of_mem ha]
  obtain ⟨h, g, ch, hfix, hyfix, agree, avg⟩ := pinned_overlap gen hn a y A B
  let F := A.filter fun x => g x ∈ B
  let Z := V.filter fun x => (h : Perm X) x ∈ U
  have mapF : F.map (Function.Embedding.subtype (· ∉ P)) = Z \ P := by
    ext x
    rw [mem_map, mem_sdiff]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨htA, htB⟩ := mem_filter.mp ht
      exact ⟨mem_filter.mpr ⟨mem_subtype.mp htA, (agree t).symm ▸ mem_subtype.mp htB⟩, t.2⟩
    · rintro ⟨hx, hP⟩
      obtain ⟨xV, xU⟩ := mem_filter.mp hx
      refine ⟨⟨x,hP⟩, mem_filter.mpr ⟨mem_subtype.mpr xV, mem_subtype.mpr ?_⟩, rfl⟩
      simpa only [← agree] using xU
  have zi : Z ∩ P = {a} := by
    ext x
    simp only [Z, P, mem_inter, mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨_, hU⟩, hxa | rfl⟩
      · exact hxa
      · exact (hy (hyfix ▸ hU)).elim
    · rintro rfl
      exact ⟨⟨av, by rwa [hfix]⟩, Or.inl rfl⟩
  have count := card_sdiff_add_card_inter Z P
  rw [← mapF, card_map, zi, card_singleton] at count
  have mapZ : Z.map (h : Perm X).toEmbedding =
      U ∩ U.map ((h*b : alternatingGroup X) : Perm X).toEmbedding := by
    ext x
    simp only [Z, V, mem_inter, mem_map, mem_filter, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨v, ⟨⟨u, hu, rfl⟩, hU⟩, rfl⟩
      exact ⟨hU, u, hu, rfl⟩
    · rintro ⟨hU, u, hu, rfl⟩
      exact ⟨(b : Perm X) u, ⟨⟨u, hu, rfl⟩, hU⟩, rfl⟩
  have len : Short S (Fintype.card X^3*(2*Fintype.card X^3) + Fintype.card X^3) (h*b) := by
    apply short_mul _ cb
    exact short_mono (by gcongr; exact Fintype.card_subtype_le _) ch
  have hin : ((h*b : alternatingGroup X) : Perm X) a ∈ U := by
    change (h : Perm X) ((b : Perm X) a) ∈ U
    rwa [ba, hfix]
  have hout : ((h*b : alternatingGroup X) : Perm X) ((p : Perm X) a) ∉ U := by
    change (h : Perm X) ((b : Perm X) ((p : Perm X) a)) ∉ U
    rwa [by', hyfix]
  obtain ⟨c, ne, cost, bound⟩ := short_nontrivial_commutator hp len a hin hout
  change (c : Perm X).support.card ≤ 3 * (U ∩ U.map _).card at bound
  rw [← mapZ, card_map, ← count] at bound
  exact ⟨c, F.card, ne, cost, by simpa only [rest, cardA, cardB] using avg, bound⟩

end BabaiSeressPinnedOverlap

#print axioms BabaiSeressPinnedOverlap.reduce_by_short_conjugation
