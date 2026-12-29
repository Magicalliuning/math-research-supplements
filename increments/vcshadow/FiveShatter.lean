import SixGap

/-! Any antichain of at least six sets on five points shatters at least
|L| - 3 pairs. No VC bound or minimum-size hypothesis is needed. -/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {L M : Finset (Finset α)} {W Q : Finset α} {x y i : α}

theorem ac_card_le_shatter_sperner (hac : IsAC M) (hs : usedPoints M ⊆ Q) :
    let P := Q.filter fun i => M.Shatters {i}
    M.card ≤ P.card.choose (P.card / 2) := by
  intro P
  let T := M.image fun A => A ∩ P
  have hsub (A B : Finset α) (ha : A ∈ M) (hb : B ∈ M) (h : A ∩ P ⊆ B ∩ P) : A ⊆ B := by
    intro j hj
    by_cases hp : j ∈ P
    · exact (mem_inter.mp (h (mem_inter.mpr ⟨hj,hp⟩))).1
    · by_contra hjb
      have hsh : M.Shatters {j} := by
        intro S hS
        rcases S.eq_empty_or_nonempty with rfl | hne
        · exact ⟨B,hb,by ext k;simp [hjb]⟩
        · have he : S = {j} := eq_of_subset_of_card_le hS
            (by rw [card_singleton];exact card_pos.mpr hne)
          subst he
          exact ⟨A,ha,by ext k;simp [hj]⟩
      exact hp (mem_filter.mpr ⟨hs (in_used ha hj),hsh⟩)
  have hinj : Set.InjOn (fun A : Finset α => A ∩ P) M := by
    intro A ha B hb he
    exact hac A ha B hb (hsub A B ha hb he.subset)
  have htac : IsAC T := by
    intro X hx Y hy hxy
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hy
    exact congrArg (· ∩ P) (hac A ha B hb (hsub A B ha hb hxy))
  have htused : usedPoints T ⊆ P := by
    intro j hj
    obtain ⟨X,hx,hjx⟩ := mem_used.mp hj
    obtain ⟨A,_,rfl⟩ := mem_image.mp hx
    exact (mem_inter.mp hjx).2
  have hc := ac_sperner htac
  rw [card_image_of_injOn hinj] at hc
  exact hc.trans ((Nat.choose_le_choose _ (card_le_card htused)).trans (Nat.choose_le_middle _ _))

theorem sperner_floor (hac : IsAC M) (hs : usedPoints M ⊆ Q) (hq : Q.card ≤ 4) :
    let p := (Q.filter fun i => M.Shatters {i}).card
    M.card ≤ 6 ∧ (2 ≤ M.card → 2 ≤ p) ∧ (3 ≤ M.card → 3 ≤ p) ∧ (4 ≤ M.card → 4 ≤ p) := by
  intro p
  have hb : M.card ≤ p.choose (p / 2) := ac_card_le_shatter_sperner hac hs
  have hp : p ≤ 4 := (card_le_card (filter_subset _ _)).trans hq
  have h1 : M.card ≤ 6 := hb.trans (by interval_cases p <;> decide)
  refine ⟨h1,?_,?_,?_⟩
  · intro h; by_contra! hlt; interval_cases p <;> norm_num [Nat.choose] at hb <;> omega
  · intro h; by_contra! hlt; interval_cases p <;> norm_num [Nat.choose] at hb <;> omega
  · intro h; by_contra! hlt; interval_cases p <;> norm_num [Nat.choose] at hb <;> omega

theorem pair_shatters_of_split (hne : x ≠ i)
    (h1 : (L.memberSubfamily x).Shatters {i}) (h0 : (L.nonMemberSubfamily x).Shatters {i}) :
    L.Shatters {x,i} := by
  intro S hS
  by_cases hx : x ∈ S
  · have hs' : S.erase x ⊆ {i} := fun j hj => by
      have := hS (mem_erase.mp hj).2
      exact (mem_insert.mp this).resolve_left (mem_erase.mp hj).1
    obtain ⟨B,hb,he⟩ := h1 hs'
    obtain ⟨hmem,hnx⟩ := mem_memberSubfamily.mp hb
    refine ⟨insert x B,hmem,?_⟩
    ext j
    simp only [mem_inter,mem_insert,mem_singleton]
    have hbe := Finset.ext_iff.mp he j
    simp only [mem_inter,mem_singleton,mem_erase] at hbe
    by_cases hjx : j = x
    · subst hjx;simp [hx]
    · simp only [hjx,false_or,ne_eq,not_false_eq_true,true_and] at hbe ⊢;exact hbe
  · have hs' : S ⊆ {i} := fun j hj =>
      (mem_insert.mp (hS hj)).resolve_left fun e => hx (e ▸ hj)
    obtain ⟨B,hb,he⟩ := h0 hs'
    obtain ⟨hmem,hnx⟩ := mem_nonMemberSubfamily.mp hb
    refine ⟨B,hmem,?_⟩
    ext j
    simp only [mem_inter,mem_insert,mem_singleton]
    have hbe := Finset.ext_iff.mp he j
    simp only [mem_inter,mem_singleton] at hbe
    by_cases hjx : j = x
    · subst hjx;simp [hnx,hx]
    · simp only [hjx,false_or];exact hbe

theorem deg_shat_ge (hac : IsAC L) (hs : usedPoints L ⊆ W) (hw : W.card = 5)
    (hx : x ∈ W) :
    let a := (L.memberSubfamily x).card
    let b := (L.nonMemberSubfamily x).card
    let d := ((W.erase x).filter fun i => ({x,i} : Finset α) ∈ shatteredPairs L).card
    a + b = L.card ∧ a ≤ 6 ∧ b ≤ 6 ∧
    (6 ≤ a + b → 2 ≤ a → 2 ≤ b → 2 ≤ d) ∧
    (3 ≤ a → 4 ≤ b → 3 ≤ d) ∧
    (4 ≤ a → 3 ≤ b → 3 ≤ d) ∧
    (4 ≤ a → 4 ≤ b → 4 ≤ d) := by
  intro a b d
  have hq : (W.erase x).card = 4 := by have := card_erase_add_one hx;omega
  have hs1 : usedPoints (L.memberSubfamily x) ⊆ W.erase x := by
    intro j hj
    obtain ⟨B,hb,hjb⟩ := mem_used.mp hj
    obtain ⟨hmem,hnx⟩ := mem_memberSubfamily.mp hb
    exact mem_erase.mpr ⟨fun e => hnx (e ▸ hjb),hs (in_used hmem (mem_insert_of_mem hjb))⟩
  have hs0 : usedPoints (L.nonMemberSubfamily x) ⊆ W.erase x :=
    (omit_used L x).trans (erase_subset_erase x hs)
  obtain ⟨ha6,ha2,ha3,ha4⟩ := sperner_floor (link_ac hac x) hs1 hq.le
  obtain ⟨hb6,hb2,hb3,hb4⟩ := sperner_floor (hac.subfamily (omit_sub L x)) hs0 hq.le
  let P := (W.erase x).filter fun i => (L.memberSubfamily x).Shatters {i}
  let Q := (W.erase x).filter fun i => (L.nonMemberSubfamily x).Shatters {i}
  have hsub : P ∩ Q ⊆ (W.erase x).filter fun i => ({x,i} : Finset α) ∈ shatteredPairs L := by
    intro j hj
    obtain ⟨hp,hq'⟩ := mem_inter.mp hj
    obtain ⟨hne,hw'⟩ := mem_erase.mp (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hw'⟩,mem_filter.mpr
      ⟨mem_shatterer.mpr (pair_shatters_of_split hne.symm (mem_filter.mp hp).2
        (mem_filter.mp hq').2),card_pair hne.symm⟩⟩
  have hPQ : P.card + Q.card ≤ d + 4 := by
    have h1 := card_le_card hsub
    have h2 := card_union_add_card_inter P Q
    have h3 : (P ∪ Q).card ≤ 4 := (card_le_card (union_subset (filter_subset _ _)
      (filter_subset _ _))).trans hq.le
    omega
  dsimp only [P, Q, a, b, d] at *
  refine ⟨card_memberSubfamily_add_card_nonMemberSubfamily x L,ha6,hb6,?_,?_,?_,?_⟩
  · intro hsum h1 h2
    by_cases ha : a = 2
    · have := ha2 h1; have := hb4 (by omega); omega
    · by_cases hb : b = 2
      · have := ha4 (by omega); have := hb2 h2; omega
      · have := ha3 (by omega); have := hb3 (by omega); omega
  · intro h1 h2; have := ha3 h1; have := hb4 h2; omega
  · intro h1 h2; have := ha4 h1; have := hb3 h2; omega
  · intro h1 h2; have := ha4 h1; have := hb4 h2; omega

theorem pair_sperner_bounds (hac : IsAC L) (hs : usedPoints L ⊆ W) (hw : W.card = 5)
    (hx : x ∈ W) (hy : y ∈ W) (hne : x ≠ y) :
    L.card ≤ (L.memberSubfamily x).card + (L.memberSubfamily y).card + 3 ∧
    (L.memberSubfamily x).card + (L.memberSubfamily y).card ≤ L.card + 3 := by
  have h3 : ((W.erase x).erase y).card = 3 := by
    have := card_erase_add_one hx
    have := card_erase_add_one (mem_erase.mpr ⟨hne.symm,hy⟩)
    omega
  let L0 := (L.nonMemberSubfamily x).nonMemberSubfamily y
  have hL0 : L0.card ≤ 3 := small_ac (hac.subfamily ((omit_sub _ _).trans (omit_sub _ _)))
    ((card_le_card ((omit_used _ _).trans (erase_subset_erase y
      ((omit_used _ _).trans (erase_subset_erase x hs))))).trans h3.le)
  let L1 := (L.memberSubfamily x).memberSubfamily y
  have hL1 : L1.card ≤ 3 := by
    refine small_ac (link_ac (link_ac hac x) y) ((card_le_card ?_).trans h3.le)
    intro j hj
    obtain ⟨B,hb,hjb⟩ := mem_used.mp hj
    obtain ⟨hb',hny⟩ := mem_memberSubfamily.mp hb
    obtain ⟨hmem,hnx⟩ := mem_memberSubfamily.mp hb'
    have hne1 : j ≠ x := fun e => hnx (mem_insert_of_mem (e ▸ hjb))
    have hne2 : j ≠ y := fun e => hny (e ▸ hjb)
    exact mem_erase.mpr ⟨hne2,mem_erase.mpr ⟨hne1,
      hs (in_used hmem (mem_insert_of_mem (mem_insert_of_mem hjb)))⟩⟩
  let Fx := L.filter fun A => x ∈ A
  let Fy := L.filter fun A => y ∈ A
  have hcx : Fx.card = (L.memberSubfamily x).card := by
    have hi : Set.InjOn (fun A : Finset α => A.erase x) Fx := fun A ha B hb he => by
      have h1 := insert_erase (mem_filter.mp ha).2
      have h2 := insert_erase (mem_filter.mp hb).2
      exact h1.symm.trans ((congrArg (insert x) he).trans h2)
    rw [← card_image_of_injOn hi]
    congr 1
  have hcy : Fy.card = (L.memberSubfamily y).card := by
    have hi : Set.InjOn (fun A : Finset α => A.erase y) Fy := fun A ha B hb he => by
      have h1 := insert_erase (mem_filter.mp ha).2
      have h2 := insert_erase (mem_filter.mp hb).2
      exact h1.symm.trans ((congrArg (insert y) he).trans h2)
    rw [← card_image_of_injOn hi]
    congr 1
  have hc0 : (L \ (Fx ∪ Fy)).card = L0.card := by
    congr 1;ext A;simp only [mem_sdiff,mem_union,Fx,Fy,mem_filter,L0,mem_nonMemberSubfamily];tauto
  have hc1 : (Fx ∩ Fy).card = L1.card := by
    have hi : Set.InjOn (fun A : Finset α => (A.erase x).erase y) ((Fx ∩ Fy : Finset (Finset α)) : Set (Finset α)) :=
      fun A ha B hb he => by
        obtain ⟨hax,hay⟩ := mem_inter.mp ha
        obtain ⟨hbx,hby⟩ := mem_inter.mp hb
        have hxA := (mem_filter.mp hax).2; have hyA := (mem_filter.mp hay).2
        have hxB := (mem_filter.mp hbx).2; have hyB := (mem_filter.mp hby).2
        have h1 : insert x (insert y ((A.erase x).erase y)) = A := by
          rw [insert_erase (mem_erase.mpr ⟨hne.symm,hyA⟩),insert_erase hxA]
        have h2 : insert x (insert y ((B.erase x).erase y)) = B := by
          rw [insert_erase (mem_erase.mpr ⟨hne.symm,hyB⟩),insert_erase hxB]
        exact h1.symm.trans ((congrArg (fun S => insert x (insert y S)) he).trans h2)
    rw [← card_image_of_injOn hi]
    congr 1;ext B;simp only [mem_image,mem_inter,Fx,Fy,mem_filter,L1,mem_memberSubfamily]
    constructor
    · rintro ⟨A,⟨⟨ha,hxA⟩,⟨_,hyA⟩⟩,rfl⟩
      refine ⟨⟨?_,fun h => ?_⟩,notMem_erase _ _⟩
      · rwa [insert_erase (mem_erase.mpr ⟨hne.symm,hyA⟩),insert_erase hxA]
      · rcases mem_insert.mp h with hxy | hxmem
        · exact hne hxy
        · exact notMem_erase x A (mem_of_mem_erase hxmem)
    · rintro ⟨⟨hb,hnx⟩,hny⟩
      refine ⟨insert x (insert y B),⟨⟨hb,mem_insert_self _ _⟩,
        ⟨hb,mem_insert_of_mem (mem_insert_self _ _)⟩⟩,?_⟩
      rw [erase_insert (show x ∉ insert y B from hnx),erase_insert hny]
  have hun : (Fx ∪ Fy).card ≤ L.card := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hsdiff := card_sdiff_add_card_eq_card (show Fx ∪ Fy ⊆ L from union_subset (filter_subset _ _) (filter_subset _ _))
  have hui := card_union_add_card_inter Fx Fy
  omega

theorem six_link_forces_three (hac : IsAC L) (hs : usedPoints L ⊆ W) (hw : W.card = 5)
    (hx : x ∈ W) (hy : y ∈ W) (hne : x ≠ y) (h6 : (L.memberSubfamily x).card = 6) :
    3 ≤ (L.memberSubfamily y).card := by
  have h3 : ((W.erase x).erase y).card = 3 := by
    have := card_erase_add_one hx
    have := card_erase_add_one (mem_erase.mpr ⟨hne.symm,hy⟩)
    omega
  let M := L.memberSubfamily x
  have hM0 : (M.nonMemberSubfamily y).card ≤ 3 :=
    small_ac ((link_ac hac x).subfamily (omit_sub M y))
      ((card_le_card ((omit_used M y).trans (erase_subset_erase y (by
        intro j hj; obtain ⟨B,hb,hjb⟩ := mem_used.mp hj
        obtain ⟨hmem,hnx⟩ := mem_memberSubfamily.mp hb
        exact mem_erase.mpr ⟨fun e => hnx (e ▸ hjb),hs (in_used hmem (mem_insert_of_mem hjb))⟩)))).trans h3.le)
  have hMc := card_memberSubfamily_add_card_nonMemberSubfamily y M
  have hle : (M.memberSubfamily y).card ≤ (L.memberSubfamily y).card := by
    let f : Finset α → Finset α := fun B => insert x B
    have hi : Set.InjOn f (M.memberSubfamily y) := fun A ha B hb he => by
      have hna := (mem_memberSubfamily.mp (mem_memberSubfamily.mp ha).1).2
      have hnb := (mem_memberSubfamily.mp (mem_memberSubfamily.mp hb).1).2
      have h1 : (insert x A).erase x = A := erase_insert (fun h => hna (mem_insert_of_mem h))
      have h2 : (insert x B).erase x = B := erase_insert (fun h => hnb (mem_insert_of_mem h))
      exact h1.symm.trans ((congrArg (·.erase x) he).trans h2)
    rw [← card_image_of_injOn hi]
    apply card_le_card
    intro C hC
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hC
    obtain ⟨hb',hny⟩ := mem_memberSubfamily.mp hb
    obtain ⟨hmem,hnx⟩ := mem_memberSubfamily.mp hb'
    exact mem_memberSubfamily.mpr ⟨by rwa [insert_comm],
      fun h => (mem_insert.mp h).elim (fun e => hne e.symm) hny⟩
  dsimp only [M] at hM0 hMc hle
  omega

theorem sum_deg_shat (hs : usedPoints L ⊆ W) :
    ∑ x ∈ W, ((W.erase x).filter fun i => ({x,i} : Finset α) ∈ shatteredPairs L).card =
      2 * (shatteredPairs L).card := by
  have hsub : ∀ E ∈ shatteredPairs L, E ⊆ W := by
    intro E hE
    obtain ⟨hsh,_⟩ := mem_filter.mp hE
    obtain ⟨A,ha,hA⟩ := (mem_shatterer.mp hsh).exists_superset
    exact hA.trans ((in_used ha).trans hs)
  calc ∑ x ∈ W, ((W.erase x).filter fun i => ({x,i} : Finset α) ∈ shatteredPairs L).card
      = ∑ x ∈ W, ((shatteredPairs L).filter fun E => x ∈ E).card := by
        refine sum_congr rfl fun x hx => ?_
        have hi : Set.InjOn (fun i => ({x,i} : Finset α))
            ((W.erase x).filter fun i => ({x,i} : Finset α) ∈ shatteredPairs L) := by
          intro i hi j _ he
          have hne := (mem_erase.mp (mem_filter.mp hi).1).1
          dsimp only at he
          have hm : i ∈ ({x,j} : Finset α) := by rw [← he];exact mem_insert_of_mem (mem_singleton_self _)
          exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hne)
        rw [← card_image_of_injOn hi]
        congr 1;ext E;simp only [mem_image,mem_filter,mem_erase]
        constructor
        · rintro ⟨i,⟨⟨_,_⟩,hE⟩,rfl⟩;exact ⟨hE,mem_insert_self _ _⟩
        · rintro ⟨hE,hxE⟩
          obtain ⟨i,hiEq⟩ := card_eq_one.mp (show (E.erase x).card = 1 by
            have := card_erase_add_one hxE;have := (mem_filter.mp hE).2;omega)
          have hmem : i ∈ E.erase x := hiEq ▸ mem_singleton_self i
          have hix : i ≠ x := (mem_erase.mp hmem).1
          have hiE : i ∈ E := mem_of_mem_erase hmem
          have hEq : ({x,i} : Finset α) = E := by rw [← insert_erase hxE,hiEq]
          exact ⟨i,⟨⟨hix,hsub E hE hiE⟩,hEq ▸ hE⟩,hEq⟩
    _ = ∑ E ∈ shatteredPairs L, (W.filter fun x => x ∈ E).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
    _ = ∑ E ∈ shatteredPairs L, 2 := by
        refine sum_congr rfl fun E hE => ?_
        rw [filter_mem_eq_inter,inter_eq_right.mpr (hsub E hE),(mem_filter.mp hE).2]
    _ = 2 * (shatteredPairs L).card := by rw [sum_const,smul_eq_mul,mul_comm]

theorem five_shattered_pairs (hac : IsAC L) (hs : usedPoints L ⊆ W) (hw : W.card = 5)
    (h6 : 6 ≤ L.card) : L.card ≤ (shatteredPairs L).card + 3 := by
  let a (x : α) := (L.memberSubfamily x).card
  let d (x : α) := ((W.erase x).filter fun i => ({x,i} : Finset α) ∈ shatteredPairs L).card
  have hsum : ∑ x ∈ W, d x = 2 * (shatteredPairs L).card := sum_deg_shat hs
  have hN10 : L.card ≤ 10 := by
    have hc : (usedPoints L).card ≤ 5 := hw ▸ card_le_card hs
    exact (ac_sperner hac).trans
      ((Nat.choose_le_choose _ hc).trans ((Nat.choose_le_middle _ 5).trans (by decide)))
  have hpair (x y : α) (hx : x ∈ W) (hy : y ∈ W) (hne : x ≠ y) :=
    pair_sperner_bounds hac hs hw hx hy hne
  have hdeg (x : α) (hx : x ∈ W) := deg_shat_ge hac hs hw hx
  have h2sum (k : ℕ) (hk : ∀ x ∈ W, k ≤ d x) : 5 * k ≤ ∑ x ∈ W, d x := by
    calc 5 * k = ∑ _x ∈ W, k := by rw [sum_const,hw,smul_eq_mul]
      _ ≤ ∑ x ∈ W, d x := sum_le_sum hk
  have h4sum (x : α) (hx : x ∈ W) (k : ℕ) (hk : ∀ y ∈ W.erase x, k ≤ d y) :
      4 * k ≤ ∑ y ∈ W, d y := by
    have h4 : (W.erase x).card = 4 := by have := card_erase_add_one hx;omega
    calc 4 * k = ∑ _y ∈ W.erase x, k := by rw [sum_const,h4,smul_eq_mul]
      _ ≤ ∑ y ∈ W.erase x, d y := sum_le_sum hk
      _ ≤ ∑ y ∈ W, d y := sum_le_sum_of_subset (erase_subset _ _)
  have h3sum (x y : α) (hx : x ∈ W) (hy : y ∈ W) (hne : x ≠ y) (k : ℕ)
      (hk : ∀ z ∈ (W.erase x).erase y, k ≤ d z) : 3 * k ≤ ∑ z ∈ W, d z := by
    have h3 : ((W.erase x).erase y).card = 3 := by
      have := card_erase_add_one hx;have := card_erase_add_one (mem_erase.mpr ⟨hne.symm,hy⟩);omega
    calc 3 * k = ∑ _z ∈ (W.erase x).erase y, k := by rw [sum_const,h3,smul_eq_mul]
      _ ≤ ∑ z ∈ (W.erase x).erase y, d z := sum_le_sum hk
      _ ≤ ∑ z ∈ W, d z := sum_le_sum_of_subset ((erase_subset _ _).trans (erase_subset _ _))
  have hall (hN : L.card = 10) : 20 ≤ ∑ x ∈ W, d x := by
    apply h2sum 4;intro x hx;obtain ⟨hc,ha6,hb6,_,_,_,h44⟩ := hdeg x hx;exact h44 (by omega) (by omega)
  have h9 (hN : L.card = 9) : 12 ≤ ∑ x ∈ W, d x := by
    by_cases he : ∃ x ∈ W, a x ≤ 2
    · obtain ⟨x,hx,hax⟩ := he
      refine le_trans (by decide : 12 ≤ 4 * 3) (h4sum x hx 3 fun y hy => ?_)
      have hne : x ≠ y := (mem_erase.mp hy).1.symm
      have hyW := (mem_erase.mp hy).2
      obtain ⟨hc,ha6,hb6,_,h34,h43,_⟩ := hdeg y hyW
      have := (hpair x y hx hyW hne).1
      dsimp only [a, d] at *
      exact h43 (by omega) (by omega)
    · push Not at he
      refine le_trans (by decide : 12 ≤ 5 * 3) (h2sum 3 fun x hx => ?_)
      obtain ⟨hc,ha6,hb6,_,h34,h43,_⟩ := hdeg x hx
      have := he x hx
      dsimp only [a, d] at *
      by_cases h : (L.memberSubfamily x).card = 3
      · exact h34 (by omega) (by omega)
      · exact h43 (by omega) (by omega)
  have h8 (hN : L.card = 8) : 10 ≤ ∑ x ∈ W, d x := by
    by_cases h6e : ∃ x ∈ W, a x = 6
    · obtain ⟨x,hx,hax⟩ := h6e
      refine le_trans (by decide : 10 ≤ 4 * 3) (h4sum x hx 3 fun y hy => ?_)
      have hne : x ≠ y := (mem_erase.mp hy).1.symm
      have hyW := (mem_erase.mp hy).2
      have h3 := six_link_forces_three hac hs hw hx hyW hne hax
      have := (hpair x y hx hyW hne).2
      obtain ⟨hc,ha6,hb6,_,h34,h43,_⟩ := hdeg y hyW
      dsimp only [a, d] at *
      by_cases h : (L.memberSubfamily y).card ≤ 4
      · exact h34 h3 (by omega)
      · exact h43 (by omega) (by omega)
    · push Not at h6e
      by_cases h2e : ∃ x ∈ W, a x ≤ 2
      · obtain ⟨x,hx,hax⟩ := h2e
        refine le_trans (by decide : 10 ≤ 4 * 3) (h4sum x hx 3 fun y hy => ?_)
        have hne : x ≠ y := (mem_erase.mp hy).1.symm
        have hyW := (mem_erase.mp hy).2
        have := (hpair x y hx hyW hne).1
        have := h6e y hyW
        obtain ⟨hc,ha6,hb6,_,h34,h43,_⟩ := hdeg y hyW
        dsimp only [a, d] at *
        by_cases h : (L.memberSubfamily y).card ≤ 4
        · exact h34 (by omega) (by omega)
        · exact h43 (by omega) (by omega)
      · push Not at h2e
        refine le_trans (by decide : 10 ≤ 5 * 3) (h2sum 3 fun x hx => ?_)
        have := h2e x hx;have := h6e x hx
        obtain ⟨hc,ha6,hb6,_,h34,h43,_⟩ := hdeg x hx
        dsimp only [a, d] at *
        by_cases h : (L.memberSubfamily x).card ≤ 4
        · exact h34 (by omega) (by omega)
        · exact h43 (by omega) (by omega)
  have h7 (hN : L.card = 7) : 8 ≤ ∑ x ∈ W, d x := by
    by_cases h6e : ∃ x ∈ W, a x = 6
    · obtain ⟨x,hx,hax⟩ := h6e
      refine le_trans (by decide : 8 ≤ 4 * 3) (h4sum x hx 3 fun y hy => ?_)
      have hne : x ≠ y := (mem_erase.mp hy).1.symm
      have hyW := (mem_erase.mp hy).2
      have h3 := six_link_forces_three hac hs hw hx hyW hne hax
      have := (hpair x y hx hyW hne).2
      obtain ⟨hc,ha6,hb6,_,h34,h43,_⟩ := hdeg y hyW
      dsimp only [a, d] at *
      by_cases h : (L.memberSubfamily y).card = 3
      · exact h34 (by omega) (by omega)
      · exact h43 (by omega) (by omega)
    · push Not at h6e
      by_cases h1e : ∃ x ∈ W, a x ≤ 1
      · obtain ⟨x,hx,hax⟩ := h1e
        refine le_trans (by decide : 8 ≤ 4 * 2) (h4sum x hx 2 fun y hy => ?_)
        have hne : x ≠ y := (mem_erase.mp hy).1.symm
        have hyW := (mem_erase.mp hy).2
        have := (hpair x y hx hyW hne).1
        have := h6e y hyW
        obtain ⟨hc,ha6,hb6,h22,_,_,_⟩ := hdeg y hyW
        dsimp only [a, d] at *
        exact h22 (by omega) (by omega) (by omega)
      · push Not at h1e
        refine le_trans (by decide : 8 ≤ 5 * 2) (h2sum 2 fun x hx => ?_)
        have := h1e x hx;have := h6e x hx
        obtain ⟨hc,ha6,hb6,h22,_,_,_⟩ := hdeg x hx
        dsimp only [a, d] at *
        exact h22 (by omega) (by omega) (by omega)
  have h6c (hN : L.card = 6) : 6 ≤ ∑ x ∈ W, d x := by
    by_cases hb : ∃ x ∈ W, a x ≤ 1 ∨ 5 ≤ a x
    · obtain ⟨x,hx,hax⟩ := hb
      by_cases ho : ∃ y ∈ W.erase x, a y ≤ 1 ∨ 5 ≤ a y
      · obtain ⟨y,hy,hay⟩ := ho
        have hne : x ≠ y := (mem_erase.mp hy).1.symm
        have hyW := (mem_erase.mp hy).2
        have hp := hpair x y hx hyW hne
        dsimp only [a] at hax hay
        have hxy : ((L.memberSubfamily x).card ≤ 1 ∧ 5 ≤ (L.memberSubfamily y).card) ∨
            (5 ≤ (L.memberSubfamily x).card ∧ (L.memberSubfamily y).card ≤ 1) := by omega
        refine le_trans (by decide : 6 ≤ 3 * 2) (h3sum x y hx hyW hne 2 fun z hz => ?_)
        have hzW := (mem_erase.mp (mem_erase.mp hz).2).2
        have hzx : x ≠ z := (mem_erase.mp (mem_erase.mp hz).2).1.symm
        have hzy : y ≠ z := (mem_erase.mp hz).1.symm
        have hpx := hpair x z hx hzW hzx
        have hpy := hpair y z hyW hzW hzy
        obtain ⟨hc,_,_,h22,_,_,_⟩ := hdeg z hzW
        dsimp only [d] at *
        exact h22 (by omega) (by omega) (by omega)
      · push Not at ho
        refine le_trans (by decide : 6 ≤ 4 * 2) (h4sum x hx 2 fun y hy => ?_)
        have := ho y hy
        obtain ⟨hc,_,_,h22,_,_,_⟩ := hdeg y (mem_erase.mp hy).2
        dsimp only [a, d] at *
        exact h22 (by omega) (by omega) (by omega)
    · push Not at hb
      refine le_trans (by decide : 6 ≤ 5 * 2) (h2sum 2 fun x hx => ?_)
      have := hb x hx
      obtain ⟨hc,_,_,h22,_,_,_⟩ := hdeg x hx
      dsimp only [a, d] at *
      exact h22 (by omega) (by omega) (by omega)
  have hcase : L.card = 6 ∨ L.card = 7 ∨ L.card = 8 ∨ L.card = 9 ∨ L.card = 10 := by omega
  rcases hcase with h | h | h | h | h
  · have := h6c h;omega
  · have := h7 h;omega
  · have := h8 h;omega
  · have := h9 h;omega
  · have := hall h;omega

end VCShadow.Sections
#print axioms VCShadow.Sections.five_shattered_pairs