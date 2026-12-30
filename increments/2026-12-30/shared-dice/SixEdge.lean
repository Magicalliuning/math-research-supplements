import SixEdgeFive

namespace OMA.S_matching_pennies_pairwise_shared_dice.SixEdge

open BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse TriMatch LeafPeel
open CycleFive K3WGM SixEdgePoly

noncomputable section

private lemma pq_le_quarter {x : ℝ} : x * (1 - x) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (x - 1 / 2)]

private lemma pin_eq_ite {n : ℕ} (p : Die n → I) (d : Die n) (b : Bool) (x : Die n) :
    pin p d b x = if x = d then (if b then 1 else 0) else p x := by
  by_cases h : x = d
  · subst x; cases b <;> simp [pin]
  · rw [if_neg h]; exact Function.update_of_ne h _ _

private lemma avg_eq_sum_over_edges {n : ℕ} (E : Finset (Die n)) :
    ∀ (p : Die n → I) (f : Outcome n → ℝ),
      avg p f = ∑ b : E → Bool, (∏ d : E, prob (p d.1) (b d)) *
        avg (fun d => if h : d ∈ E then (if b ⟨d, h⟩ then 1 else 0) else p d) f := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    intro p f
    simp only [Finset.notMem_empty, ↓reduceDIte]
    have huniq : ∀ b : (∅ : Finset (Die n)) → Bool, b = fun x => (Finset.notMem_empty x.1 x.2).elim :=
      fun b => funext fun x => (Finset.notMem_empty x.1 x.2).elim
    rw [Fintype.sum_eq_single (fun x => (Finset.notMem_empty x.1 x.2).elim) (fun b hb => (hb (huniq b)).elim)]
    simp
  | @insert d0 E' hd0 ih =>
    intro p f
    rw [avg_split p d0 f, ih (pin p d0 false) f, ih (pin p d0 true) f]
    let eB : (Bool × (E' → Bool)) ≃ (↥(insert d0 E') → Bool) :=
      { toFun := fun ⟨b0, b'⟩ x =>
          if h : x.1 = d0 then b0
          else b' ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
        invFun := fun b => (b ⟨d0, Finset.mem_insert_self d0 E'⟩,
          fun x => b ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
        left_inv := fun ⟨b0, b'⟩ => by
          apply Prod.ext
          · simp
          · funext ⟨x, hx⟩; have hne : x ≠ d0 := fun h => hd0 (h ▸ hx); simp [hne]
        right_inv := fun b => funext fun ⟨x, hx⟩ => by
          dsimp only; split_ifs with h
          · subst x; rfl
          · rfl }
    rw [← Equiv.sum_comp eB, Fintype.sum_prod_type, Fintype.sum_bool]
    have hside (b0 : Bool) :
        prob (p d0) b0 * ∑ b' : E' → Bool, (∏ d : E', prob (pin p d0 b0 d.1) (b' d)) *
          avg (fun d => if h : d ∈ E' then (if b' ⟨d, h⟩ then 1 else 0) else pin p d0 b0 d) f =
        ∑ b' : E' → Bool, (∏ d : ↥(insert d0 E'), prob (p d.1) (eB (b0, b') d)) *
          avg (fun d => if h : d ∈ insert d0 E' then (if eB (b0, b') ⟨d, h⟩ then 1 else 0) else p d) f := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b' _
      have hprod : ∏ d : ↥(insert d0 E'), prob (p d.1) (eB (b0, b') d) =
          prob (p d0) b0 * ∏ d : E', prob (pin p d0 b0 d.1) (b' d) := by
        let eOpt : Option E' ≃ ↥(insert d0 E') :=
          { toFun := fun o => match o with
              | none => ⟨d0, Finset.mem_insert_self d0 E'⟩
              | some x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩
            invFun := fun d => if h : d.1 = d0 then none else some ⟨d.1, (Finset.mem_insert.mp d.2).resolve_left h⟩
            left_inv := fun o => by
              cases o with
              | none => simp
              | some x =>
                have hne : x.1 ≠ d0 := fun h => hd0 (h ▸ x.2)
                simp [hne]
            right_inv := fun ⟨d, hd⟩ => by
              by_cases h : d = d0
              · subst d; simp
              · simp [h] }
        rw [← Equiv.prod_comp eOpt, Fintype.prod_option]
        congr 1
        · dsimp only [eOpt, eB]; simp
        · apply Finset.prod_congr rfl; intro ⟨d, hd⟩ _
          have hne : d ≠ d0 := fun h => hd0 (h ▸ hd)
          dsimp only [eOpt, eB]; simp [pin, hne]
      have hfn : (fun d => if h : d ∈ E' then (if b' ⟨d, h⟩ then (1 : I) else 0) else pin p d0 b0 d) =
          (fun d => if h : d ∈ insert d0 E' then (if eB (b0, b') ⟨d, h⟩ then (1 : I) else 0) else p d) := by
        funext d
        by_cases h1 : d = d0
        · subst d; simp [hd0, eB, pin_eq_ite]
        · by_cases h2 : d ∈ E'
          · simp [h1, h2, eB]
          · simp [h1, h2, pin]
      rw [hprod, hfn]; ring
    have hfl : (1 - (p d0 : ℝ)) = prob (p d0) false := by simp [prob]
    have htr : (p d0 : ℝ) = prob (p d0) true := by simp [prob]
    rw [hfl, htr, hside false, hside true]; ring

private lemma mon2_eq_and_or (g : Bool → Bool → Bool)
    (hmono : ∀ a a' b b', (a = true → a' = true) → (b = true → b' = true) → g a b = true → g a' b' = true)
    (hdep0 : ∃ b, g false b ≠ g true b)
    (hdep1 : ∃ a, g a false ≠ g a true) :
    (∀ a b, g a b = (a && b)) ∨ (∀ a b, g a b = (a || b)) := by
  have h00 : g false false = false := by
    by_contra hne; have ht : g false false = true := by cases h : g false false <;> simp_all
    obtain ⟨b, hb⟩ := hdep0
    have h1 := hmono false false false b (fun h => h) (fun h => by cases h) ht
    have h2 := hmono false true false b (fun h => by cases h) (fun h => by cases h) ht
    exact hb (h1.trans h2.symm)
  have h11 : g true true = true := by
    by_contra hne; have hf : g true true = false := by cases h : g true true <;> simp_all
    obtain ⟨b, hb⟩ := hdep0
    have ha : g false b = false := by
      cases h : g false b; · rfl
      exact absurd (hmono false true b true (fun _ => rfl) (fun _ => rfl) h) (by simp [hf])
    have hb' : g true b = false := by
      cases h : g true b; · rfl
      exact absurd (hmono true true b true (fun _ => rfl) (fun _ => rfl) h) (by simp [hf])
    exact hb (ha.trans hb'.symm)
  cases h01 : g false true <;> cases h10 : g true false
  · left; intro a b; cases a <;> cases b <;> simp [h00, h01, h10, h11]
  · exfalso; obtain ⟨a, ha⟩ := hdep1; cases a <;> simp [h00, h01, h10, h11] at ha
  · exfalso; obtain ⟨b, hb⟩ := hdep0; cases b <;> simp [h00, h01, h10, h11] at hb
  · right; intro a b; cases a <;> cases b <;> simp [h00, h01, h10, h11]

private def vec7 (b0 b1 b2 b3 b4 b5 b6 : Bool) : Fin 7 → Bool
  | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3
  | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5 | ⟨6, _⟩ => b6

@[simp] private lemma vec7_0 (b0 b1 b2 b3 b4 b5 b6 : Bool) : vec7 b0 b1 b2 b3 b4 b5 b6 0 = b0 := rfl
@[simp] private lemma vec7_1 (b0 b1 b2 b3 b4 b5 b6 : Bool) : vec7 b0 b1 b2 b3 b4 b5 b6 1 = b1 := rfl
@[simp] private lemma vec7_2 (b0 b1 b2 b3 b4 b5 b6 : Bool) : vec7 b0 b1 b2 b3 b4 b5 b6 2 = b2 := rfl
@[simp] private lemma vec7_3 (b0 b1 b2 b3 b4 b5 b6 : Bool) : vec7 b0 b1 b2 b3 b4 b5 b6 3 = b3 := rfl
@[simp] private lemma vec7_4 (b0 b1 b2 b3 b4 b5 b6 : Bool) : vec7 b0 b1 b2 b3 b4 b5 b6 4 = b4 := rfl
@[simp] private lemma vec7_5 (b0 b1 b2 b3 b4 b5 b6 : Bool) : vec7 b0 b1 b2 b3 b4 b5 b6 5 = b5 := rfl
@[simp] private lemma vec7_6 (b0 b1 b2 b3 b4 b5 b6 : Bool) : vec7 b0 b1 b2 b3 b4 b5 b6 6 = b6 := rfl

/-! ## 6. Seven-player 2-regular 7-edge graphs: `C₇` and `C₃ + C₄` -/

/-- `C₇` on `Fin 7`: injective `e : Fin 7 → Fin 7` with `Adj p (e i) (e j) ↔ j = i + 1 ∨ i = j + 1`. -/
def IsC7 (p : Seven.Bias) : Prop :=
  ∃ e : Fin 7 → Fin 7, Function.Injective e ∧
    ∀ i j : Fin 7, Adj p (e i) (e j) ↔ (j = i + 1 ∨ i = j + 1)

/-- `C₃ + C₄` on `Fin 7`: disjoint 3-cycle `(e 0, e 1, e 2)` and 4-cycle `(e 3, e 4, e 5, e 6)`. -/
def IsC3C4 (p : Seven.Bias) : Prop :=
  ∃ e : Fin 7 → Fin 7, Function.Injective e ∧
    ∀ i j : Fin 7, Adj p (e i) (e j) ↔
      (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (i = 1 ∧ (j = 0 ∨ j = 2)) ∨ (i = 2 ∧ (j = 0 ∨ j = 1)) ∨
      (i = 3 ∧ (j = 4 ∨ j = 6)) ∨ (i = 4 ∧ (j = 3 ∨ j = 5)) ∨
      (i = 5 ∧ (j = 4 ∨ j = 6)) ∨ (i = 6 ∧ (j = 5 ∨ j = 3))

/-- Every 2-regular graph on `Fin 7` is either `C₇` or `C₃ + C₄`. -/
theorem seven_eq_seven_classify (p : Seven.Bias)
    (hdeg2 : ∀ i : Fin 7, (adjSet p Finset.univ i).card = 2) :
    IsC7 p ∨ IsC3C4 p := by
  have adj_iff_eq {x y z : Fin 7} (hxy : Adj p x y) (hxz : Adj p x z) (hyz : y ≠ z) :
      adjSet p Finset.univ x = {y, z} :=
    (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset (mem_adjSet.mpr ⟨Finset.mem_univ _, hxy⟩)
        (Finset.singleton_subset_iff.mpr (mem_adjSet.mpr ⟨Finset.mem_univ _, hxz⟩)))
      (by rw [hdeg2 x, Finset.card_pair hyz])).symm
  have other_nbr {x y : Fin 7} (hxy : Adj p x y) :
      ∃ z : Fin 7, z ≠ x ∧ z ≠ y ∧ Adj p x z ∧ adjSet p Finset.univ x = {y, z} := by
    have hc : ((adjSet p Finset.univ x).erase y).card = 1 := by
      rw [Finset.card_erase_of_mem (mem_adjSet.mpr ⟨Finset.mem_univ _, hxy⟩), hdeg2 x]
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hc
    have hz_mem : z ∈ (adjSet p Finset.univ x).erase y := by rw [hz_eq]; simp
    obtain ⟨hzy, hza⟩ := Finset.mem_erase.mp hz_mem
    have hxz := (mem_adjSet.mp hza).2
    exact ⟨z, hxz.ne.symm, hzy, hxz, adj_iff_eq hxy hxz hzy.symm⟩
  -- Walk from `v0`: `v0 - v1 - v2 - ...`
  let v0 : Fin 7 := 0
  obtain ⟨v1, v6, hv16, hv0_eq⟩ := Finset.card_eq_two.mp (hdeg2 v0)
  have h01 : Adj p v0 v1 := (mem_adjSet.mp (by rw [hv0_eq]; simp : v1 ∈ adjSet p Finset.univ v0)).2
  have h06 : Adj p v0 v6 := (mem_adjSet.mp (by rw [hv0_eq]; simp : v6 ∈ adjSet p Finset.univ v0)).2
  obtain ⟨v2, hv21, hv20, h12, hv1_eq⟩ := other_nbr h01.symm
  by_cases hv26 : v2 = v6
  · -- Component `{v0, v1, v6}` is a `C₃`; remaining 4 vertices form a 2-regular graph, hence a `C₄`!
    right; subst v2
    have hv6_eq : adjSet p Finset.univ v6 = {v0, v1} := adj_iff_eq h06.symm h12.symm h01.ne
    let C : Finset (Fin 7) := {v0, v1, v6}
    have hC3 : C.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01.ne, h06.ne]), Finset.card_pair hv16]
    have hR4 : (Finset.univ \ C).card = 4 := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C); simp [hC3] at this; exact this
    have hclosed {x y : Fin 7} (hx : x ∉ C) (hxy : Adj p x y) : y ∉ C := by
      intro hy; simp only [C, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with hy' | hy' | hy'
      · have hm : x ∈ adjSet p Finset.univ v0 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hy' ▸ hxy).symm⟩
        rw [hv0_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact hx (by rcases hm with h' | h' <;> simp [C, h'])
      · have hm : x ∈ adjSet p Finset.univ v1 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hy' ▸ hxy).symm⟩
        rw [hv1_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact hx (by rcases hm with h' | h' <;> simp [C, h'])
      · have hm : x ∈ adjSet p Finset.univ v6 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hy' ▸ hxy).symm⟩
        rw [hv6_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact hx (by rcases hm with h' | h' <;> simp [C, h'])
    obtain ⟨w0, hw0R⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ C).card)
    have hw0C := (Finset.mem_sdiff.mp hw0R).2
    obtain ⟨w1, w3, hw13, hw0_eq⟩ := Finset.card_eq_two.mp (hdeg2 w0)
    have ha01 : Adj p w0 w1 := (mem_adjSet.mp (by rw [hw0_eq]; simp : w1 ∈ adjSet p Finset.univ w0)).2
    have ha03 : Adj p w0 w3 := (mem_adjSet.mp (by rw [hw0_eq]; simp : w3 ∈ adjSet p Finset.univ w0)).2
    have hw1C : w1 ∉ C := hclosed hw0C ha01
    have hw3C : w3 ∉ C := hclosed hw0C ha03
    obtain ⟨w2, hw21, hw20, ha12, hw1_eq⟩ := other_nbr ha01.symm
    have hw2C : w2 ∉ C := hclosed hw1C ha12
    have hw23 : w2 ≠ w3 := by
      intro heq; subst w2
      have hT : ({w0, w1, w3} : Finset (Fin 7)) ⊆ Finset.univ \ C :=
        Finset.insert_subset hw0R (Finset.insert_subset (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw1C⟩)
          (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw3C⟩)))
      have hT3 : ({w0, w1, w3} : Finset (Fin 7)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [ha01.ne, ha03.ne]), Finset.card_pair hw13]
      have hrem : ((Finset.univ \ C) \ {w0, w1, w3}).card = 1 := by
        have := Finset.card_sdiff_add_card_eq_card hT; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ \ C) \ {w0, w1, w3}).card)
      obtain ⟨hzR, hzn⟩ := Finset.mem_sdiff.mp hz
      have hw3_eq := adj_iff_eq ha03.symm ha12.symm ha01.ne
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [hdeg2 z]; decide : 0 < (adjSet p Finset.univ z).card)
      have hzu := (mem_adjSet.mp hu).2
      have huR : u ∈ Finset.univ \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hclosed (Finset.mem_sdiff.mp hzR).2 hzu⟩
      have hu_n : u ∉ ({w0, w1, w3} : Finset (Fin 7)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (hu' | hu' | hu')
        · have hm : z ∈ adjSet p Finset.univ w0 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hu' ▸ hzu).symm⟩
          rw [hw0_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          exact hzn (by rcases hm with h' | h' <;> simp [h'])
        · have hm : z ∈ adjSet p Finset.univ w1 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hu' ▸ hzu).symm⟩
          rw [hw1_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          exact hzn (by rcases hm with h' | h' <;> simp [h'])
        · have hm : z ∈ adjSet p Finset.univ w3 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hu' ▸ hzu).symm⟩
          rw [hw3_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          exact hzn (by rcases hm with h' | h' <;> simp [h'])
      have : ({z, u} : Finset (Fin 7)) ⊆ (Finset.univ \ C) \ {w0, w1, w3} :=
        Finset.insert_subset hz (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨huR, hu_n⟩))
      have := Finset.card_le_card this; rw [Finset.card_pair hzu.ne, hrem] at this; omega
    obtain ⟨u, hu3, hu0, ha3u, hw3_eq⟩ := other_nbr ha03.symm
    have huC : u ∉ C := hclosed hw3C ha3u
    have hu2 : u = w2 := by
      have hsub : ({w0, w1, w2, w3} : Finset (Fin 7)) ⊆ Finset.univ \ C :=
        Finset.insert_subset hw0R (Finset.insert_subset (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw1C⟩)
          (Finset.insert_subset (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw2C⟩)
            (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw3C⟩))))
      have hc4 : ({w0, w1, w2, w3} : Finset (Fin 7)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [ha01.ne, hw20.symm, ha03.ne]),
            Finset.card_insert_of_notMem (by simp [hw21.symm, hw13]), Finset.card_pair hw23]
      have hEq : Finset.univ \ C = {w0, w1, w2, w3} := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have huR : u ∈ Finset.univ \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huC⟩
      rw [hEq] at huR; simp only [Finset.mem_insert, Finset.mem_singleton] at huR
      rcases huR with hu' | hu' | hu' | hu'
      · exact (hu0 hu').elim
      · have hm : w3 ∈ adjSet p Finset.univ w1 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hu' ▸ ha3u).symm⟩
        rw [hw1_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h' | h'
        · exact (ha03.ne h'.symm).elim
        · exact (hw23 h'.symm).elim
      · exact hu'
      · exact (hu3 hu').elim
    subst u
    have hw2_eq : adjSet p Finset.univ w2 = {w1, w3} := adj_iff_eq ha12.symm ha3u.symm hw13
    let e : Fin 7 → Fin 7 := ![v0, v1, v6, w0, w1, w2, w3]
    have hne_cw (x y : Fin 7) (hx : x ∈ C) (hy : y ∉ C) : x ≠ y := fun h => hy (h ▸ hx)
    have he_inj : Function.Injective e := by
      have hm0 : v0 ∈ C := by simp [C]
      have hm1 : v1 ∈ C := by simp [C]
      have hm6 : v6 ∈ C := by simp [C]
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hij
      all_goals first
        | rfl
        | exact False.elim (by first
            | exact hne_cw _ _ hm0 hw0C hij | exact hne_cw _ _ hm0 hw1C hij
            | exact hne_cw _ _ hm0 hw2C hij | exact hne_cw _ _ hm0 hw3C hij
            | exact hne_cw _ _ hm1 hw0C hij | exact hne_cw _ _ hm1 hw1C hij
            | exact hne_cw _ _ hm1 hw2C hij | exact hne_cw _ _ hm1 hw3C hij
            | exact hne_cw _ _ hm6 hw0C hij | exact hne_cw _ _ hm6 hw1C hij
            | exact hne_cw _ _ hm6 hw2C hij | exact hne_cw _ _ hm6 hw3C hij
            | exact hne_cw _ _ hm0 hw0C hij.symm | exact hne_cw _ _ hm0 hw1C hij.symm
            | exact hne_cw _ _ hm0 hw2C hij.symm | exact hne_cw _ _ hm0 hw3C hij.symm
            | exact hne_cw _ _ hm1 hw0C hij.symm | exact hne_cw _ _ hm1 hw1C hij.symm
            | exact hne_cw _ _ hm1 hw2C hij.symm | exact hne_cw _ _ hm1 hw3C hij.symm
            | exact hne_cw _ _ hm6 hw0C hij.symm | exact hne_cw _ _ hm6 hw1C hij.symm
            | exact hne_cw _ _ hm6 hw2C hij.symm | exact hne_cw _ _ hm6 hw3C hij.symm
            | exact h01.ne hij | exact h01.ne.symm hij | exact h06.ne hij | exact h06.ne.symm hij
            | exact hv16 hij | exact hv16.symm hij
            | exact ha01.ne hij | exact ha01.ne.symm hij | exact ha03.ne hij | exact ha03.ne.symm hij
            | exact hw20 hij | exact hw20.symm hij | exact hw21 hij | exact hw21.symm hij
            | exact hw13 hij | exact hw13.symm hij | exact hw23 hij | exact hw23.symm hij)
    refine ⟨e, he_inj, fun i j => ?_⟩
    have hiff : Adj p (e i) (e j) ↔ e j ∈ adjSet p Finset.univ (e i) := by
      rw [mem_adjSet]; exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, And.right⟩
    rw [hiff]
    have hadj_e (i : Fin 7) : adjSet p Finset.univ (e i) =
        match i with
        | 0 => {e 1, e 2} | 1 => {e 0, e 2} | 2 => {e 0, e 1}
        | 3 => {e 4, e 6} | 4 => {e 3, e 5} | 5 => {e 4, e 6} | 6 => {e 3, e 5} := by
      fin_cases i
      · exact hv0_eq
      · exact hv1_eq
      · exact hv6_eq
      · exact hw0_eq
      · exact hw1_eq
      · exact hw2_eq
      · exact hw3_eq
    rw [hadj_e i]
    fin_cases i <;> fin_cases j <;> simp only [Finset.mem_insert, Finset.mem_singleton, he_inj.eq_iff] <;> decide
  · -- `v2 ≠ v6`: walk to `v3`, check `v3 = v6` (→ `C₄ + C₃`) or else `v4, v5` (→ `C₇`)!
    obtain ⟨v3, hv32, hv31, h23, hv2_eq⟩ := other_nbr h12.symm
    have hv30 : v3 ≠ v0 := fun h => by
      have hm : v2 ∈ adjSet p Finset.univ v0 := mem_adjSet.mpr ⟨Finset.mem_univ _, (h ▸ h23).symm⟩
      rw [hv0_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h' | h'
      · exact hv21 h'
      · exact hv26 h'
    by_cases hv36 : v3 = v6
    · -- Component `{v0, v1, v2, v6}` is a `C₄`; remaining 3 vertices form a `C₃`!
      right; subst v3
      have hv6_eq : adjSet p Finset.univ v6 = {v0, v2} := adj_iff_eq h06.symm h23.symm hv20.symm
      let Q : Finset (Fin 7) := {v0, v1, v2, v6}
      have hQ4 : Q.card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [h01.ne, hv20.symm, h06.ne]),
            Finset.card_insert_of_notMem (by simp [hv21.symm, hv16]), Finset.card_pair hv26]
      have hR3 : (Finset.univ \ Q).card = 3 := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Q); simp [hQ4] at this; exact this
      obtain ⟨a, b, c, hab, hac, hbc, hReq⟩ := Finset.card_eq_three.mp hR3
      have hclosed {x y : Fin 7} (hx : x ∉ Q) (hxy : Adj p x y) : y ∉ Q := by
        intro hy; simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with hy' | hy' | hy' | hy'
        · have hm : x ∈ adjSet p Finset.univ v0 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hy' ▸ hxy).symm⟩
          rw [hv0_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          exact hx (by rcases hm with h' | h' <;> simp [Q, h'])
        · have hm : x ∈ adjSet p Finset.univ v1 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hy' ▸ hxy).symm⟩
          rw [hv1_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          exact hx (by rcases hm with h' | h' <;> simp [Q, h'])
        · have hm : x ∈ adjSet p Finset.univ v2 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hy' ▸ hxy).symm⟩
          rw [hv2_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          exact hx (by rcases hm with h' | h' <;> simp [Q, h'])
        · have hm : x ∈ adjSet p Finset.univ v6 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hy' ▸ hxy).symm⟩
          rw [hv6_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          exact hx (by rcases hm with h' | h' <;> simp [Q, h'])
      have hsub_R (x : Fin 7) (hx : x ∈ Finset.univ \ Q) : adjSet p Finset.univ x = (Finset.univ \ Q).erase x :=
        Finset.eq_of_subset_of_card_le
          (fun y hy => Finset.mem_erase.mpr ⟨(mem_adjSet.mp hy).2.ne.symm,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hclosed (Finset.mem_sdiff.mp hx).2 (mem_adjSet.mp hy).2⟩⟩)
          (by rw [Finset.card_erase_of_mem hx, hR3, hdeg2 x])
      have haR : a ∈ Finset.univ \ Q := by rw [hReq]; simp
      have hbR : b ∈ Finset.univ \ Q := by rw [hReq]; simp
      have hcR : c ∈ Finset.univ \ Q := by rw [hReq]; simp
      have ha_eq : adjSet p Finset.univ a = {b, c} := by
        rw [hsub_R a haR, hReq, Finset.erase_insert (by simp [hab, hac])]
      have hb_eq : adjSet p Finset.univ b = {a, c} := by
        rw [hsub_R b hbR, hReq, Finset.insert_comm a b, Finset.erase_insert (by simp [hab.symm, hbc])]
      have hc_eq : adjSet p Finset.univ c = {a, b} := by
        rw [hsub_R c hcR, hReq]
        ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hxc, rfl | rfl | rfl⟩
          · exact .inl rfl
          · exact .inr rfl
          · exact (hxc rfl).elim
        · rintro (rfl | rfl)
          · exact ⟨hac, .inl rfl⟩
          · exact ⟨hbc, .inr (.inl rfl)⟩
      let e : Fin 7 → Fin 7 := ![a, b, c, v0, v1, v2, v6]
      have hne_qr (x y : Fin 7) (hx : x ∈ Q) (hy : y ∉ Q) : x ≠ y := fun h => hy (h ▸ hx)
      have haQ := (Finset.mem_sdiff.mp haR).2
      have hbQ := (Finset.mem_sdiff.mp hbR).2
      have hcQ := (Finset.mem_sdiff.mp hcR).2
      have he_inj : Function.Injective e := by
        have hm0 : v0 ∈ Q := by simp [Q]
        have hm1 : v1 ∈ Q := by simp [Q]
        have hm2 : v2 ∈ Q := by simp [Q]
        have hm6 : v6 ∈ Q := by simp [Q]
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hij
        all_goals first
          | rfl
          | exact False.elim (by first
              | exact hne_qr _ _ hm0 haQ hij | exact hne_qr _ _ hm0 hbQ hij | exact hne_qr _ _ hm0 hcQ hij
              | exact hne_qr _ _ hm1 haQ hij | exact hne_qr _ _ hm1 hbQ hij | exact hne_qr _ _ hm1 hcQ hij
              | exact hne_qr _ _ hm2 haQ hij | exact hne_qr _ _ hm2 hbQ hij | exact hne_qr _ _ hm2 hcQ hij
              | exact hne_qr _ _ hm6 haQ hij | exact hne_qr _ _ hm6 hbQ hij | exact hne_qr _ _ hm6 hcQ hij
              | exact hne_qr _ _ hm0 haQ hij.symm | exact hne_qr _ _ hm0 hbQ hij.symm | exact hne_qr _ _ hm0 hcQ hij.symm
              | exact hne_qr _ _ hm1 haQ hij.symm | exact hne_qr _ _ hm1 hbQ hij.symm | exact hne_qr _ _ hm1 hcQ hij.symm
              | exact hne_qr _ _ hm2 haQ hij.symm | exact hne_qr _ _ hm2 hbQ hij.symm | exact hne_qr _ _ hm2 hcQ hij.symm
              | exact hne_qr _ _ hm6 haQ hij.symm | exact hne_qr _ _ hm6 hbQ hij.symm | exact hne_qr _ _ hm6 hcQ hij.symm
              | exact hab hij | exact hab.symm hij | exact hac hij | exact hac.symm hij | exact hbc hij | exact hbc.symm hij
              | exact h01.ne hij | exact h01.ne.symm hij | exact hv20 hij | exact hv20.symm hij
              | exact h06.ne hij | exact h06.ne.symm hij | exact hv21 hij | exact hv21.symm hij
              | exact hv16 hij | exact hv16.symm hij | exact hv26 hij | exact Ne.symm hv26 hij)
      refine ⟨e, he_inj, fun i j => ?_⟩
      have hiff : Adj p (e i) (e j) ↔ e j ∈ adjSet p Finset.univ (e i) := by
        rw [mem_adjSet]; exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, And.right⟩
      rw [hiff]
      have hadj_e (i : Fin 7) : adjSet p Finset.univ (e i) =
          match i with
          | 0 => {e 1, e 2} | 1 => {e 0, e 2} | 2 => {e 0, e 1}
          | 3 => {e 4, e 6} | 4 => {e 3, e 5} | 5 => {e 4, e 6} | 6 => {e 3, e 5} := by
        fin_cases i
        · exact ha_eq
        · exact hb_eq
        · exact hc_eq
        · exact hv0_eq
        · exact hv1_eq
        · exact hv2_eq
        · exact hv6_eq
      rw [hadj_e i]
      fin_cases i <;> fin_cases j <;> simp only [Finset.mem_insert, Finset.mem_singleton, he_inj.eq_iff] <;> decide
    · -- `v3 ≠ v6`: walk backwards from `v6` to `v5`!
      obtain ⟨v5, hv56, hv50, h56, hv6_eq⟩ := other_nbr h06.symm
      have hv51 : v5 ≠ v1 := fun h => by
        have hm : v6 ∈ adjSet p Finset.univ v1 := mem_adjSet.mpr ⟨Finset.mem_univ _, (h ▸ h56).symm⟩
        rw [hv1_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h' | h'
        · exact h06.ne h'.symm
        · exact hv26 h'.symm
      have hv52 : v5 ≠ v2 := fun h => by
        have hm : v6 ∈ adjSet p Finset.univ v2 := mem_adjSet.mpr ⟨Finset.mem_univ _, (h ▸ h56).symm⟩
        rw [hv2_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h' | h'
        · exact hv16 h'.symm
        · exact hv36 h'.symm
      by_cases hv53 : v5 = v3
      · -- Component `{v0, v1, v2, v3, v6}` is a `C₅`; remaining 2 vertices can't be 2-regular! Contradiction!
        subst v5
        have hP5 : ({v0, v1, v2, v3, v6} : Finset (Fin 7)).card = 5 := by
          rw [Finset.card_insert_of_notMem (by simp [h01.ne, hv20.symm, hv30.symm, h06.ne]),
              Finset.card_insert_of_notMem (by simp [hv21.symm, hv31.symm, hv16]),
              Finset.card_insert_of_notMem (by simp [hv32.symm, hv26]), Finset.card_pair hv36]
        have hR2 : (Finset.univ \ {v0, v1, v2, v3, v6}).card = 2 := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ {v0, v1, v2, v3, v6}); simp [hP5] at this; exact this
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ {v0, v1, v2, v3, v6}).card)
        have hxn := (Finset.mem_sdiff.mp hx).2
        have hv3_eq := adj_iff_eq h23.symm h56.symm hv26
        have hsub : adjSet p Finset.univ x ⊆ (Finset.univ \ {v0, v1, v2, v3, v6}).erase x := by
          intro y hy
          have hxy := (mem_adjSet.mp hy).2
          refine Finset.mem_erase.mpr ⟨hxy.ne.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (hy' | hy' | hy' | hy' | hy')
          · have hm : x ∈ adjSet p Finset.univ v0 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hy' ▸ hxy).symm⟩
            rw [hv0_eq] at hm; exact hxn (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with h' | h' <;> simp [h'])
          · have hm : x ∈ adjSet p Finset.univ v1 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hy' ▸ hxy).symm⟩
            rw [hv1_eq] at hm; exact hxn (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with h' | h' <;> simp [h'])
          · have hm : x ∈ adjSet p Finset.univ v2 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hy' ▸ hxy).symm⟩
            rw [hv2_eq] at hm; exact hxn (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with h' | h' <;> simp [h'])
          · have hm : x ∈ adjSet p Finset.univ v3 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hy' ▸ hxy).symm⟩
            rw [hv3_eq] at hm; exact hxn (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with h' | h' <;> simp [h'])
          · have hm : x ∈ adjSet p Finset.univ v6 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hy' ▸ hxy).symm⟩
            rw [hv6_eq] at hm; exact hxn (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with h' | h' <;> simp [h'])
        have := Finset.card_le_card hsub; rw [hdeg2 x, Finset.card_erase_of_mem hx, hR2] at this; omega
      · -- Exactly 6 distinct vertices `{v0, v1, v2, v3, v5, v6}`! Let `v4` be the unique 7th vertex!
        left
        let P : Finset (Fin 7) := {v0, v1, v2, v3, v5, v6}
        have hP6 : P.card = 6 := by
          rw [Finset.card_insert_of_notMem (by simp [h01.ne, hv20.symm, hv30.symm, hv50.symm, h06.ne]),
              Finset.card_insert_of_notMem (by simp [hv21.symm, hv31.symm, hv51.symm, hv16]),
              Finset.card_insert_of_notMem (by simp [hv32.symm, hv52.symm, hv26]),
              Finset.card_insert_of_notMem (by simp [Ne.symm hv53, hv36]),
              Finset.card_pair hv56]
        have hR1 : (Finset.univ \ P).card = 1 := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ P); simp [hP6] at this; exact this
        obtain ⟨v4, hv4_eq⟩ := Finset.card_eq_one.mp hR1
        have hv4P : v4 ∉ P := (Finset.mem_sdiff.mp (by rw [hv4_eq]; simp : v4 ∈ Finset.univ \ P)).2
        have hv40 : v4 ≠ v0 := fun h => hv4P (by simp [P, h])
        have hv41 : v4 ≠ v1 := fun h => hv4P (by simp [P, h])
        have hv42 : v4 ≠ v2 := fun h => hv4P (by simp [P, h])
        have hv43 : v4 ≠ v3 := fun h => hv4P (by simp [P, h])
        have hv45 : v4 ≠ v5 := fun h => hv4P (by simp [P, h])
        have hv46 : v4 ≠ v6 := fun h => hv4P (by simp [P, h])
        have hnbr_v4 (x : Fin 7) (hx : Adj p v4 x) : x = v3 ∨ x = v5 := by
          have hxP : x ∈ P := by
            by_contra hnot
            have hm : x ∈ Finset.univ \ P := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
            rw [hv4_eq, Finset.mem_singleton] at hm; exact hx.ne hm.symm
          simp only [P, Finset.mem_insert, Finset.mem_singleton] at hxP
          rcases hxP with hx' | hx' | hx' | hx' | hx' | hx'
          · have hm : v4 ∈ adjSet p Finset.univ v0 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hx' ▸ hx).symm⟩
            rw [hv0_eq] at hm; simp [hv41, hv46] at hm
          · have hm : v4 ∈ adjSet p Finset.univ v1 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hx' ▸ hx).symm⟩
            rw [hv1_eq] at hm; simp [hv40, hv42] at hm
          · have hm : v4 ∈ adjSet p Finset.univ v2 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hx' ▸ hx).symm⟩
            rw [hv2_eq] at hm; simp [hv41, hv43] at hm
          · exact .inl hx'
          · exact .inr hx'
          · have hm : v4 ∈ adjSet p Finset.univ v6 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hx' ▸ hx).symm⟩
            rw [hv6_eq] at hm; simp [hv40, hv45] at hm
        have hv4_nbr : adjSet p Finset.univ v4 = {v3, v5} :=
          Finset.eq_of_subset_of_card_le
            (fun x hx => by rcases hnbr_v4 x (mem_adjSet.mp hx).2 with rfl | rfl <;> simp)
            (by rw [Finset.card_pair (Ne.symm hv53), hdeg2 v4])
        have h34 : Adj p v3 v4 := (mem_adjSet.mp (by rw [hv4_nbr]; simp : v3 ∈ adjSet p Finset.univ v4)).2.symm
        have h45 : Adj p v4 v5 := (mem_adjSet.mp (by rw [hv4_nbr]; simp : v5 ∈ adjSet p Finset.univ v4)).2
        have hv3_eq : adjSet p Finset.univ v3 = {v2, v4} := adj_iff_eq h23.symm h34 hv42.symm
        have hv5_eq : adjSet p Finset.univ v5 = {v4, v6} := adj_iff_eq h45.symm h56.symm hv46
        let e : Fin 7 → Fin 7 := fun i => match i with
          | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4 | 5 => v5 | 6 => v6
        have hlt_ne (i j : Fin 7) (h : i < j) : e i ≠ e j := by
          fin_cases i <;> fin_cases j <;> try (exfalso; revert h; decide)
          · exact h01.ne
          · exact hv20.symm
          · exact hv30.symm
          · exact hv40.symm
          · exact hv50.symm
          · exact h06.ne
          · exact hv21.symm
          · exact hv31.symm
          · exact hv41.symm
          · exact hv51.symm
          · exact hv16
          · exact hv32.symm
          · exact hv42.symm
          · exact hv52.symm
          · exact hv26
          · exact hv43.symm
          · exact Ne.symm hv53
          · exact hv36
          · exact hv45
          · exact hv46
          · exact hv56
        have he_inj : Function.Injective e := fun i j hij => by
          rcases lt_trichotomy i j with h | rfl | h
          · exact (hlt_ne i j h hij).elim
          · rfl
          · exact (hlt_ne j i h hij.symm).elim
        refine ⟨e, he_inj, fun i j => ?_⟩
        have hiff : Adj p (e i) (e j) ↔ e j ∈ adjSet p Finset.univ (e i) := by
          rw [mem_adjSet]; exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, And.right⟩
        rw [hiff]
        have hadj_e (i : Fin 7) : adjSet p Finset.univ (e i) =
            match i with
            | 0 => {e 1, e 6} | 1 => {e 0, e 2} | 2 => {e 1, e 3}
            | 3 => {e 2, e 4} | 4 => {e 3, e 5} | 5 => {e 4, e 6} | 6 => {e 0, e 5} := by
          fin_cases i
          · exact hv0_eq
          · exact hv1_eq
          · exact hv2_eq
          · exact hv3_eq
          · exact hv4_nbr
          · exact hv5_eq
          · exact hv6_eq
        rw [hadj_e i]
        fin_cases i <;> fin_cases j <;> simp only [Finset.mem_insert, Finset.mem_singleton, he_inj.eq_iff] <;> decide

/-! ### `C₇` all-AND polynomial bound (`≤ 47 / 10000`) via 17-leaf exact rational box tree -/

private lemma x1x_box_le {x lo hi m : ℝ} (hlo : lo ≤ x) (hhi : x ≤ hi)
    (h : (hi ≤ 1 / 2 ∧ hi * (1 - hi) ≤ m) ∨ (1 / 2 ≤ lo ∧ lo * (1 - lo) ≤ m) ∨ 1 / 4 ≤ m) :
    x * (1 - x) ≤ m := by
  rcases h with ⟨hh, hm⟩ | ⟨hl, hm⟩ | hm
  · have hid : hi * (1 - hi) - x * (1 - x) = (hi - x) * (1 - hi - x) := by ring
    have := mul_nonneg (sub_nonneg.mpr hhi) (by linarith only [hhi, hh] : 0 ≤ 1 - hi - x)
    linarith only [hid, this, hm]
  · have hid : lo * (1 - lo) - x * (1 - x) = (x - lo) * (lo + x - 1) := by ring
    have := mul_nonneg (sub_nonneg.mpr hlo) (by linarith only [hlo, hl] : 0 ≤ lo + x - 1)
    linarith only [hid, this, hm]
  · linarith only [pq_le_quarter (x := x), hm]

private lemma quad_box_le {x lo hi A B m : ℝ} (hlo : lo ≤ x) (hhi : x ≤ hi)
    (hfl : A * lo * (1 - lo) + B * lo ^ 2 ≤ m)
    (hfr : A * hi * (1 - hi) + B * hi ^ 2 ≤ m)
    (hmid : B < A → lo ≤ A / (2 * (A - B)) → A / (2 * (A - B)) ≤ hi →
      A ^ 2 ≤ 4 * (A - B) * m) :
    A * x * (1 - x) + B * x ^ 2 ≤ m := by
  by_cases hBA : A ≤ B
  · have hlt : lo ≤ hi := hlo.trans hhi
    by_cases heq : lo = hi
    · have : x = lo := le_antisymm (hhi.trans heq.symm.le) hlo; rw [this]; exact hfl
    · have hd : 0 < hi - lo := sub_pos.mpr (lt_of_le_of_ne hlt heq)
      have hid : (hi - lo) * (A * x * (1 - x) + B * x ^ 2) =
          (hi - x) * (A * lo * (1 - lo) + B * lo ^ 2) +
          (x - lo) * (A * hi * (1 - hi) + B * hi ^ 2) -
          (hi - lo) * (B - A) * (hi - x) * (x - lo) := by ring
      have h1 := mul_le_mul_of_nonneg_left hfl (sub_nonneg.mpr hhi)
      have h2 := mul_le_mul_of_nonneg_left hfr (sub_nonneg.mpr hlo)
      have h3 : 0 ≤ (hi - lo) * (B - A) * (hi - x) * (x - lo) :=
        mul_nonneg (mul_nonneg (mul_nonneg hd.le (sub_nonneg.mpr hBA)) (sub_nonneg.mpr hhi)) (sub_nonneg.mpr hlo)
      have h4 : (hi - lo) * (A * x * (1 - x) + B * x ^ 2) ≤ (hi - lo) * m := by linarith only [hid, h1, h2, h3]
      exact le_of_mul_le_mul_left h4 hd
  · push Not at hBA
    set v := A / (2 * (A - B))
    have hD : 0 < A - B := sub_pos.mpr hBA
    have hsq (t : ℝ) : A * t * (1 - t) + B * t ^ 2 = A ^ 2 / (4 * (A - B)) - (A - B) * (t - v) ^ 2 := by
      unfold v; field_simp; ring
    by_cases hvl : v < lo
    · have h1 : (lo - v) ^ 2 ≤ (x - v) ^ 2 := pow_le_pow_left₀ (by linarith only [hvl]) (by linarith only [hlo]) 2
      have hm := mul_le_mul_of_nonneg_left h1 hD.le
      linarith only [hsq x, hsq lo, hm, hfl]
    · by_cases hvr : hi < v
      · have h1 : (v - hi) ^ 2 ≤ (v - x) ^ 2 := pow_le_pow_left₀ (by linarith only [hvr]) (by linarith only [hhi]) 2
        have hm := mul_le_mul_of_nonneg_left h1 hD.le
        have hs1 : (hi - v) ^ 2 = (v - hi) ^ 2 := by ring
        have hs2 : (x - v) ^ 2 = (v - x) ^ 2 := by ring
        linarith only [hsq x, hsq hi, hm, hs1, hs2, hfr]
      · have hpk := hmid hBA (le_of_not_gt hvl) (le_of_not_gt hvr)
        have hpeak : A ^ 2 / (4 * (A - B)) ≤ m := by rw [div_le_iff₀ (by positivity)]; linarith only [hpk]
        have hnn : 0 ≤ (A - B) * (x - v) ^ 2 := mul_nonneg hD.le (sq_nonneg _)
        linarith only [hsq x, hpeak, hnn]

private lemma c7_box_le (a0 a1 b0 b1 c0 c1 mb mc A00 C10 C01 A11 Q0 Q1 : ℝ)
    {a b c d e x y : ℝ}
    (ha0 : a0 ≤ a) (ha1 : a ≤ a1) (hb0 : b0 ≤ b) (hb1 : b ≤ b1) (hc0 : c0 ≤ c) (hc1 : c ≤ c1)
    (hd : d ∈ Set.Icc (9 / 20 : ℝ) (22 / 25)) (he : e ∈ Set.Icc (9 / 20 : ℝ) (22 / 25))
    (hx : x ∈ Set.Icc (9 / 20 : ℝ) (22 / 25)) (hy : y ∈ Set.Icc (9 / 20 : ℝ) (22 / 25))
    (ha_nn : 0 ≤ a) (hb_nn : 0 ≤ b) (hc_nn : 0 ≤ c)
    (ha_le1 : a ≤ 1) (hb_le1 : b ≤ 1) (hc_le1 : c ≤ 1)
    (hmb : b * (1 - b) ≤ mb) (hmc : c * (1 - c) ≤ mc)
    (hA00 : ∀ t, a0 ≤ t → t ≤ a1 → (b1 * c1) * t * (1 - t) + (mb * mc) * t ^ 2 ≤ 4 * A00)
    (hC10 : ∀ t, a0 ≤ t → t ≤ a1 → (mb * c1) * t * (1 - t) + (mb * mc) * t ^ 2 ≤ (25 / 2) * C10)
    (hC01 : ∀ t, a0 ≤ t → t ≤ a1 → (b1 * mc) * t * (1 - t) + (mb * mc) * t ^ 2 ≤ (50 / 11) * C01)
    (hA11 : (1 / 16 : ℝ) * a1 * mb * mc ≤ A11)
    (hQ0 : ∀ t, 9 / 20 ≤ t → t ≤ 22 / 25 → A00 * t * (1 - t) + C10 * t ^ 2 ≤ Q0)
    (hQ1 : ∀ t, 9 / 20 ≤ t → t ≤ 22 / 25 → C01 * t * (1 - t) + A11 * t ^ 2 ≤ Q1)
    (hFin : ∀ t, 9 / 20 ≤ t → t ≤ 22 / 25 → Q0 * t * (1 - t) + Q1 * t ^ 2 ≤ 47 / 10000)
    (hord : (1 - b) * d * (1 - e) * (1 - a * c) ≤ (1 - c) * (1 - d) * e * (1 - a * b)) :
    a * b * c * d * e *
      ((1 - d) * (1 - e) * (1 - a * (b + c - b * c)) * (x * y * (1 - x * y)) +
       (1 - b) * d * (1 - e) * (1 - a * c) * (x * (1 - x) * y) +
       (1 - c) * (1 - d) * e * (1 - a * b) * (x * y * (1 - y)) +
       (1 - b) * (1 - c) * d * e * (x * (1 - x) * y * (1 - y))) ≤ 47 / 10000 := by
  have h1a := sub_nonneg.mpr ha_le1
  have h1b := sub_nonneg.mpr hb_le1
  have h1c := sub_nonneg.mpr hc_le1
  have hd0 : 0 ≤ d := by linarith only [hd.1]
  have he0 : 0 ≤ e := by linarith only [he.1]
  have hd1 : 0 ≤ 1 - d := by linarith only [hd.2]
  have he1 : 0 ≤ 1 - e := by linarith only [he.2]
  have hx0 : 0 ≤ x := by linarith only [hx.1]
  have hy0 : 0 ≤ y := by linarith only [hy.1]
  have hx1 : 0 ≤ 1 - x := by linarith only [hx.2]
  have hy1 : 0 ≤ 1 - y := by linarith only [hy.2]
  have hmb_nn : 0 ≤ mb := (mul_nonneg hb_nn h1b).trans hmb
  have hmc_nn : 0 ≤ mc := (mul_nonneg hc_nn h1c).trans hmc
  have hb1_nn : 0 ≤ b1 := hb_nn.trans hb1
  have hc1_nn : 0 ≤ c1 := hc_nn.trans hc1
  -- `(x, y)` bounds
  have hxy00 : x * y * (1 - x * y) ≤ 1 / 4 := pq_le_quarter (x := x * y)
  have hxy11 : x * (1 - x) * y * (1 - y) ≤ 1 / 16 := by
    have h1 := mul_le_mul (pq_le_quarter (x := x)) (pq_le_quarter (x := y)) (mul_nonneg hy0 hy1) (by norm_num)
    linarith only [h1]
  have hxy_sym : x * y * (2 - x - y) ≤ 3 / 10 := by
    set u := Real.sqrt (x * y)
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    have hu2 : u ^ 2 = x * y := Real.sq_sqrt (mul_nonneg hx0 hy0)
    have ham : 2 * u ≤ x + y := by
      have : 0 ≤ (Real.sqrt x - Real.sqrt y) ^ 2 := sq_nonneg _
      rw [sub_sq, Real.sq_sqrt hx0, Real.sq_sqrt hy0,
          show 2 * Real.sqrt x * Real.sqrt y = 2 * u by rw [mul_assoc, ← Real.sqrt_mul hx0]] at this
      linarith only [this]
    have hcub : u ^ 2 * (1 - u) ≤ 4 / 27 := by
      have hid : (4 / 27 : ℝ) - u ^ 2 * (1 - u) = (3 * u - 2) ^ 2 * (3 * u + 1) / 27 := by ring
      have : 0 ≤ (3 * u - 2) ^ 2 * (3 * u + 1) / 27 := by positivity
      linarith only [hid, this]
    have h1 := mul_le_mul_of_nonneg_left (show 2 - x - y ≤ 2 * (1 - u) by linarith only [ham]) (mul_nonneg hx0 hy0)
    rw [← hu2] at h1 ⊢
    linarith only [h1, hcub]
  have hxy01 : x * y * (1 - y) ≤ 22 / 100 := by
    have h1 := mul_le_mul hx.2 (pq_le_quarter (x := y)) (mul_nonneg hy0 hy1) (by norm_num)
    linarith only [h1]
  -- Middle `(c10, c01)` combination using `hord`.
  set c10 := (1 - b) * d * (1 - e) * (1 - a * c)
  set c01 := (1 - c) * (1 - d) * e * (1 - a * b)
  have hc10_nn : 0 ≤ c10 := mul_nonneg (mul_nonneg (mul_nonneg h1b hd0) he1) (by nlinarith [ha_le1, hc_le1, ha_nn, hc_nn])
  have hmid_xy : c10 * (x * (1 - x) * y) + c01 * (x * y * (1 - y)) ≤ (8 / 100) * c10 + (22 / 100) * c01 := by
    have heq : c10 * (x * (1 - x) * y) + c01 * (x * y * (1 - y)) =
        c10 * (x * y * (2 - x - y)) + (c01 - c10) * (x * y * (1 - y)) := by ring
    rw [heq]
    have h1 := mul_le_mul_of_nonneg_left hxy_sym hc10_nn
    have h2 := mul_le_mul_of_nonneg_left hxy01 (sub_nonneg.mpr hord)
    linarith only [h1, h2]
  -- Bound the four `(a, b, c)` coefficients!
  have hK00 : (1 / 4 : ℝ) * (a * b * c * (1 - a * (b + c - b * c))) ≤ A00 := by
    have hid : a * b * c * (1 - a * (b + c - b * c)) =
        (b * c) * a * (1 - a) + ((b * (1 - b)) * (c * (1 - c))) * a ^ 2 := by ring
    rw [hid]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul hb1 hc1 hc_nn hb1_nn) (mul_nonneg ha_nn h1a)
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul hmb hmc (mul_nonneg hc_nn h1c) hmb_nn) (sq_nonneg a)
    have h3 := hA00 a ha0 ha1
    linarith only [h1, h2, h3]
  have hK10 : (8 / 100 : ℝ) * (a * (b * (1 - b)) * c * (1 - a * c)) ≤ C10 := by
    have hid : a * (b * (1 - b)) * c * (1 - a * c) =
        ((b * (1 - b)) * c) * a * (1 - a) + ((b * (1 - b)) * (c * (1 - c))) * a ^ 2 := by ring
    rw [hid]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul hmb hc1 hc_nn hmb_nn) (mul_nonneg ha_nn h1a)
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul hmb hmc (mul_nonneg hc_nn h1c) hmb_nn) (sq_nonneg a)
    have h3 := hC10 a ha0 ha1
    linarith only [h1, h2, h3]
  have hK01 : (22 / 100 : ℝ) * (a * b * (c * (1 - c)) * (1 - a * b)) ≤ C01 := by
    have hid : a * b * (c * (1 - c)) * (1 - a * b) =
        (b * (c * (1 - c))) * a * (1 - a) + ((b * (1 - b)) * (c * (1 - c))) * a ^ 2 := by ring
    rw [hid]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul hb1 hmc (mul_nonneg hc_nn h1c) hb1_nn) (mul_nonneg ha_nn h1a)
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul hmb hmc (mul_nonneg hc_nn h1c) hmb_nn) (sq_nonneg a)
    have h3 := hC01 a ha0 ha1
    linarith only [h1, h2, h3]
  have hK11 : (1 / 16 : ℝ) * (a * (b * (1 - b)) * (c * (1 - c))) ≤ A11 := by
    have h1 := mul_le_mul ha1 (mul_le_mul hmb hmc (mul_nonneg hc_nn h1c) hmb_nn)
      (mul_nonneg (mul_nonneg hb_nn h1b) (mul_nonneg hc_nn h1c)) (ha_nn.trans ha1)
    linarith only [h1, hA11]
  have htot1 : a * b * c * d * e *
      ((1 - d) * (1 - e) * (1 - a * (b + c - b * c)) * (x * y * (1 - x * y)) +
       c10 * (x * (1 - x) * y) + c01 * (x * y * (1 - y)) +
       (1 - b) * (1 - c) * d * e * (x * (1 - x) * y * (1 - y))) ≤
      (e * (1 - e)) * (A00 * d * (1 - d) + C10 * d ^ 2) +
      e ^ 2 * (C01 * d * (1 - d) + A11 * d ^ 2) := by
    have h00' := mul_le_mul_of_nonneg_left hxy00
      (mul_nonneg (mul_nonneg hd1 he1)
        (by
          have hbc1 : b + c - b * c ≤ 1 := by linarith only [mul_nonneg h1b h1c]
          have hbc0 : 0 ≤ b + c - b * c := by
            linarith only [hb_nn, hc_nn, mul_le_mul_of_nonneg_left hc_le1 hb_nn]
          exact sub_nonneg.mpr (mul_le_one₀ ha_le1 hbc0 hbc1)))
    have h11' := mul_le_mul_of_nonneg_left hxy11
      (mul_nonneg (mul_nonneg h1b h1c) (mul_nonneg hd0 he0))
    have hsub := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h00' hmid_xy) h11')
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha_nn hb_nn) hc_nn) hd0) he0)
    have hrew : a * b * c * d * e *
        ((1 - d) * (1 - e) * (1 - a * (b + c - b * c)) * (1 / 4) +
         ((8 / 100) * c10 + (22 / 100) * c01) +
         (1 - b) * (1 - c) * d * e * (1 / 16)) =
        (e * (1 - e)) * (((1 / 4) * (a * b * c * (1 - a * (b + c - b * c)))) * d * (1 - d) +
          ((8 / 100) * (a * (b * (1 - b)) * c * (1 - a * c))) * d ^ 2) +
        e ^ 2 * (((22 / 100) * (a * b * (c * (1 - c)) * (1 - a * b))) * d * (1 - d) +
          ((1 / 16) * (a * (b * (1 - b)) * (c * (1 - c)))) * d ^ 2) := by unfold c10 c01; ring
    have hstep0 := mul_le_mul_of_nonneg_right hK00 (mul_nonneg hd0 hd1)
    have hstep1 := mul_le_mul_of_nonneg_right hK10 (sq_nonneg d)
    have hstep2 := mul_le_mul_of_nonneg_right hK01 (mul_nonneg hd0 hd1)
    have hstep3 := mul_le_mul_of_nonneg_right hK11 (sq_nonneg d)
    have htot0 := add_le_add (mul_le_mul_of_nonneg_left (add_le_add hstep0 hstep1) (mul_nonneg he0 he1))
      (mul_le_mul_of_nonneg_left (add_le_add hstep2 hstep3) (sq_nonneg e))
    linarith only [hsub, hrew, htot0]
  have hQ0_d := hQ0 d hd.1 hd.2
  have hQ1_d := hQ1 d hd.1 hd.2
  have hfin_e := hFin e he.1 he.2
  have htot2 := add_le_add (mul_le_mul_of_nonneg_left hQ0_d (mul_nonneg he0 he1))
    (mul_le_mul_of_nonneg_left hQ1_d (sq_nonneg e))
  linarith only [htot1, htot2, hfin_e]

private lemma c7_leaf (a0 a1 b0 b1 c0 c1 mb mc A00 C10 C01 A11 Q0 Q1 : ℝ)
    {a b c d e x y : ℝ}
    (ha : a ∈ Set.Icc (9 / 20 : ℝ) (22 / 25)) (hb : b ∈ Set.Icc (9 / 20 : ℝ) (22 / 25))
    (hc : c ∈ Set.Icc (9 / 20 : ℝ) (22 / 25)) (hd : d ∈ Set.Icc (9 / 20 : ℝ) (22 / 25))
    (he : e ∈ Set.Icc (9 / 20 : ℝ) (22 / 25)) (hx : x ∈ Set.Icc (9 / 20 : ℝ) (22 / 25))
    (hy : y ∈ Set.Icc (9 / 20 : ℝ) (22 / 25))
    (hord : (1 - b) * d * (1 - e) * (1 - a * c) ≤ (1 - c) * (1 - d) * e * (1 - a * b))
    (ha0 : a0 ≤ a) (ha1 : a ≤ a1) (hb0 : b0 ≤ b) (hb1 : b ≤ b1) (hc0 : c0 ≤ c) (hc1 : c ≤ c1)
    (hm_b : (b1 ≤ 1 / 2 ∧ b1 * (1 - b1) ≤ mb) ∨ (1 / 2 ≤ b0 ∧ b0 * (1 - b0) ≤ mb) ∨ 1 / 4 ≤ mb)
    (hm_c : (c1 ≤ 1 / 2 ∧ c1 * (1 - c1) ≤ mc) ∨ (1 / 2 ≤ c0 ∧ c0 * (1 - c0) ≤ mc) ∨ 1 / 4 ≤ mc)
    (hA00_l : (b1 * c1) * a0 * (1 - a0) + (mb * mc) * a0 ^ 2 ≤ 4 * A00)
    (hA00_r : (b1 * c1) * a1 * (1 - a1) + (mb * mc) * a1 ^ 2 ≤ 4 * A00)
    (hA00_m : mb * mc < b1 * c1 → a0 ≤ (b1 * c1) / (2 * (b1 * c1 - mb * mc)) →
      (b1 * c1) / (2 * (b1 * c1 - mb * mc)) ≤ a1 → (b1 * c1) ^ 2 ≤ 4 * (b1 * c1 - mb * mc) * (4 * A00))
    (hC10_l : (mb * c1) * a0 * (1 - a0) + (mb * mc) * a0 ^ 2 ≤ (25 / 2) * C10)
    (hC10_r : (mb * c1) * a1 * (1 - a1) + (mb * mc) * a1 ^ 2 ≤ (25 / 2) * C10)
    (hC10_m : mb * mc < mb * c1 → a0 ≤ (mb * c1) / (2 * (mb * c1 - mb * mc)) →
      (mb * c1) / (2 * (mb * c1 - mb * mc)) ≤ a1 → (mb * c1) ^ 2 ≤ 4 * (mb * c1 - mb * mc) * ((25 / 2) * C10))
    (hC01_l : (b1 * mc) * a0 * (1 - a0) + (mb * mc) * a0 ^ 2 ≤ (50 / 11) * C01)
    (hC01_r : (b1 * mc) * a1 * (1 - a1) + (mb * mc) * a1 ^ 2 ≤ (50 / 11) * C01)
    (hC01_m : mb * mc < b1 * mc → a0 ≤ (b1 * mc) / (2 * (b1 * mc - mb * mc)) →
      (b1 * mc) / (2 * (b1 * mc - mb * mc)) ≤ a1 → (b1 * mc) ^ 2 ≤ 4 * (b1 * mc - mb * mc) * ((50 / 11) * C01))
    (hA11 : (1 / 16 : ℝ) * a1 * mb * mc ≤ A11)
    (hQ0_l : A00 * (9 / 20) * (1 - 9 / 20) + C10 * (9 / 20) ^ 2 ≤ Q0)
    (hQ0_r : A00 * (22 / 25) * (1 - 22 / 25) + C10 * (22 / 25) ^ 2 ≤ Q0)
    (hQ0_m : C10 < A00 → (9 / 20 : ℝ) ≤ A00 / (2 * (A00 - C10)) → A00 / (2 * (A00 - C10)) ≤ 22 / 25 →
      A00 ^ 2 ≤ 4 * (A00 - C10) * Q0)
    (hQ1_l : C01 * (9 / 20) * (1 - 9 / 20) + A11 * (9 / 20) ^ 2 ≤ Q1)
    (hQ1_r : C01 * (22 / 25) * (1 - 22 / 25) + A11 * (22 / 25) ^ 2 ≤ Q1)
    (hQ1_m : A11 < C01 → (9 / 20 : ℝ) ≤ C01 / (2 * (C01 - A11)) → C01 / (2 * (C01 - A11)) ≤ 22 / 25 →
      C01 ^ 2 ≤ 4 * (C01 - A11) * Q1)
    (hF_l : Q0 * (9 / 20) * (1 - 9 / 20) + Q1 * (9 / 20) ^ 2 ≤ 47 / 10000)
    (hF_r : Q0 * (22 / 25) * (1 - 22 / 25) + Q1 * (22 / 25) ^ 2 ≤ 47 / 10000)
    (hF_m : Q1 < Q0 → (9 / 20 : ℝ) ≤ Q0 / (2 * (Q0 - Q1)) → Q0 / (2 * (Q0 - Q1)) ≤ 22 / 25 →
      Q0 ^ 2 ≤ 4 * (Q0 - Q1) * (47 / 10000)) :
    a * b * c * d * e *
      ((1 - d) * (1 - e) * (1 - a * (b + c - b * c)) * (x * y * (1 - x * y)) +
       (1 - b) * d * (1 - e) * (1 - a * c) * (x * (1 - x) * y) +
       (1 - c) * (1 - d) * e * (1 - a * b) * (x * y * (1 - y)) +
       (1 - b) * (1 - c) * d * e * (x * (1 - x) * y * (1 - y))) ≤ 47 / 10000 :=
  c7_box_le a0 a1 b0 b1 c0 c1 mb mc A00 C10 C01 A11 Q0 Q1 ha0 ha1 hb0 hb1 hc0 hc1 hd he hx hy
    (by linarith only [ha.1]) (by linarith only [hb.1]) (by linarith only [hc.1])
    (by linarith only [ha.2]) (by linarith only [hb.2]) (by linarith only [hc.2])
    (x1x_box_le hb0 hb1 hm_b) (x1x_box_le hc0 hc1 hm_c)
    (fun t h0 h1 => quad_box_le h0 h1 hA00_l hA00_r hA00_m)
    (fun t h0 h1 => quad_box_le h0 h1 hC10_l hC10_r hC10_m)
    (fun t h0 h1 => quad_box_le h0 h1 hC01_l hC01_r hC01_m)
    hA11
    (fun t h0 h1 => quad_box_le h0 h1 hQ0_l hQ0_r hQ0_m)
    (fun t h0 h1 => quad_box_le h0 h1 hQ1_l hQ1_r hQ1_m)
    (fun t h0 h1 => quad_box_le h0 h1 hF_l hF_r hF_m) hord

local macro "go_leaf " a0:term:max a1:term:max b0:term:max b1:term:max c0:term:max c1:term:max mb:term:max mc:term:max
    A00:term:max C10:term:max C01:term:max A11:term:max Q0:term:max Q1:term:max : tactic =>
  `(tactic| exact c7_leaf $a0 $a1 $b0 $b1 $c0 $c1 $mb $mc $A00 $C10 $C01 $A11 $Q0 $Q1
    (by assumption) (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) (by assumption)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num))

private lemma c7_split_any (p : Fin 7 → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (k : Fin 7) :
    (∏ i : Fin 7, p i) *
      (∑ z : Fin 7 → Bool, (∏ i : Fin 7, if z i then p i else 1 - p i) *
        (if (∏ i : Fin 7, if z i && z (i + 1) then (0 : ℝ) else 1) = 1 then 1 else 0)) ≤
    (4 * p k - 3 * p k ^ 2) / 256 := by
  have hT_le : (∑ z : Fin 7 → Bool, (∏ i : Fin 7, if z i then p i else 1 - p i) *
        (if (∏ i : Fin 7, if z i && z (i + 1) then (0 : ℝ) else 1) = 1 then 1 else 0)) ≤
      (1 - p k) * (1 - p (k + 1) * p (k + 2)) * (1 - p (k + 3) * p (k + 4)) * (1 - p (k + 5) * p (k + 6)) +
      p k * (1 - p (k + 1)) * (1 - p (k + 6)) * (1 - p (k + 2) * p (k + 3)) * (1 - p (k + 4) * p (k + 5)) := by
    have hterm (z : Fin 7 → Bool) :
        (if (∏ i : Fin 7, if z i && z (i + 1) then (0 : ℝ) else 1) = 1 then (1 : ℝ) else 0) ≤
        (if !z k then
          (if z (k + 1) && z (k + 2) then 0 else 1) *
          (if z (k + 3) && z (k + 4) then 0 else 1) *
          (if z (k + 5) && z (k + 6) then 0 else 1) else 0) +
        (if z k then
          (if z (k + 1) then 0 else 1) * (if z (k + 6) then 0 else 1) *
          (if z (k + 2) && z (k + 3) then 0 else 1) *
          (if z (k + 4) && z (k + 5) then 0 else 1) else 0) := by
      have hnz (j : Fin 7) (hall : ∏ i : Fin 7, (if z i && z (i + 1) then (0 : ℝ) else 1) = 1) :
          (z j && z (j + 1)) = false := by
        by_contra hc; have ht : (z j && z (j + 1)) = true := Bool.eq_true_of_not_eq_false hc
        have h0 : ∏ i : Fin 7, (if z i && z (i + 1) then (0 : ℝ) else 1) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [ht])
        linarith
      by_cases h1 : ∏ i : Fin 7, (if z i && z (i + 1) then (0 : ℝ) else 1) = 1
      · rw [if_pos h1]
        have h0 := hnz k h1; have h1' := hnz (k + 1) h1; have h2 := hnz (k + 2) h1
        have h3 := hnz (k + 3) h1; have h4 := hnz (k + 4) h1; have h5 := hnz (k + 5) h1; have h6 := hnz (k + 6) h1
        have hk12 : k + 1 + 1 = k + 2 := by rw [add_assoc]; rfl
        have hk23 : k + 2 + 1 = k + 3 := by rw [add_assoc]; rfl
        have hk34 : k + 3 + 1 = k + 4 := by rw [add_assoc]; rfl
        have hk45 : k + 4 + 1 = k + 5 := by rw [add_assoc]; rfl
        have hk56 : k + 5 + 1 = k + 6 := by rw [add_assoc]; rfl
        have hk60 : k + 6 + 1 = k := by rw [add_assoc, show (6 : Fin 7) + 1 = 0 from rfl, add_zero]
        rw [hk12] at h1'; rw [hk23] at h2; rw [hk34] at h3; rw [hk45] at h4; rw [hk56] at h5; rw [hk60] at h6
        cases hzk : z k
        · simp only [hzk, Bool.not_false, Bool.false_eq_true, ↓reduceIte, h1', h3, h5, mul_one, add_zero, le_refl]
        · rw [hzk, Bool.true_and] at h0; rw [hzk, Bool.and_true] at h6
          simp only [hzk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h0, h6, h2, h4, mul_one, zero_add, le_refl]
      · rw [if_neg h1]; split_ifs <;> norm_num
    have hsum_le :
        (∑ z : Fin 7 → Bool, (∏ i : Fin 7, if z i then p i else 1 - p i) *
          (if (∏ i : Fin 7, if z i && z (i + 1) then (0 : ℝ) else 1) = 1 then 1 else 0)) ≤
        ∑ z : Fin 7 → Bool, (∏ i : Fin 7, if z i then p i else 1 - p i) *
          ((if !z k then
              (if z (k + 1) && z (k + 2) then 0 else 1) *
              (if z (k + 3) && z (k + 4) then 0 else 1) *
              (if z (k + 5) && z (k + 6) then 0 else 1) else 0) +
           (if z k then
              (if z (k + 1) then 0 else 1) * (if z (k + 6) then 0 else 1) *
              (if z (k + 2) && z (k + 3) then 0 else 1) *
              (if z (k + 4) && z (k + 5) then 0 else 1) else 0)) :=
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hterm z)
        (Finset.prod_nonneg fun i _ => by split_ifs; exact (hp i).1; exact sub_nonneg.mpr (hp i).2)
    let eSh : (Fin 7 → Bool) ≃ (Fin 7 → Bool) :=
      { toFun := fun z j => z (k + j), invFun := fun w i => w (i - k),
        left_inv := fun z => funext fun i => by simp, right_inv := fun w => funext fun j => by simp }
    have hmu_eq (w : Fin 7 → Bool) :
        (∏ i : Fin 7, if eSh.symm w i then p i else 1 - p i) =
        ∏ j : Fin 7, if w j then p (k + j) else 1 - p (k + j) := by
      rw [← Equiv.prod_comp (Equiv.addLeft k)]; apply Finset.prod_congr rfl; intro j _; simp [eSh]
    refine hsum_le.trans_eq ?_
    rw [← Equiv.sum_comp eSh.symm]
    let e7 : (Bool × ((Bool × Bool) × (Bool × Bool)) × (Bool × Bool)) ≃ (Fin 7 → Bool) :=
      { toFun := fun ⟨b0, ⟨⟨b2, b3⟩, ⟨b4, b5⟩⟩, ⟨b1, b6⟩⟩ => vec7 b0 b1 b2 b3 b4 b5 b6
        invFun := fun w => (w 0, ((w 2, w 3), (w 4, w 5)), (w 1, w 6))
        left_inv := fun ⟨_, ⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun w => funext fun i => by fin_cases i <;> rfl }
    rw [← Equiv.sum_comp e7]
    have hsh (w : Fin 7 → Bool) (j : Fin 7) : eSh.symm w (k + j) = w j := by simp [eSh]
    simp_rw [hmu_eq, show ∀ w, eSh.symm w k = w 0 from fun w => by simpa using hsh w 0,
      show ∀ w, eSh.symm w (k + 1) = w 1 from fun w => hsh w 1,
      show ∀ w, eSh.symm w (k + 2) = w 2 from fun w => hsh w 2,
      show ∀ w, eSh.symm w (k + 3) = w 3 from fun w => hsh w 3,
      show ∀ w, eSh.symm w (k + 4) = w 4 from fun w => hsh w 4,
      show ∀ w, eSh.symm w (k + 5) = w 5 from fun w => hsh w 5,
      show ∀ w, eSh.symm w (k + 6) = w 6 from fun w => hsh w 6]
    have hsum2 (u v : ℝ) :
        ∑ x : Bool × Bool, (if x.1 then u else 1 - u) * (if x.2 then v else 1 - v) *
          (if x.1 && x.2 then (0 : ℝ) else 1) = 1 - u * v := by
      simp [Fintype.sum_prod_type, Fintype.sum_bool]; ring
    have hsum00 (u v : ℝ) :
        ∑ x : Bool × Bool, (if x.1 then u else 1 - u) * (if x.1 then (0 : ℝ) else 1) *
          (if x.2 then v else 1 - v) * (if x.2 then 0 else 1) = (1 - u) * (1 - v) := by
      simp [Fintype.sum_prod_type, Fintype.sum_bool]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hB0 : ∑ xy : ((Bool × Bool) × (Bool × Bool)) × (Bool × Bool),
        (∏ j : Fin 7, if e7 (false, xy) j then p (k + j) else 1 - p (k + j)) *
        ((if !e7 (false, xy) 0 then
            (if e7 (false, xy) 1 && e7 (false, xy) 2 then (0 : ℝ) else 1) *
            (if e7 (false, xy) 3 && e7 (false, xy) 4 then 0 else 1) *
            (if e7 (false, xy) 5 && e7 (false, xy) 6 then 0 else 1) else 0) +
         (if e7 (false, xy) 0 then
            (if e7 (false, xy) 1 then 0 else 1) * (if e7 (false, xy) 6 then 0 else 1) *
            (if e7 (false, xy) 2 && e7 (false, xy) 3 then 0 else 1) *
            (if e7 (false, xy) 4 && e7 (false, xy) 5 then 0 else 1) else 0)) =
        (1 - p k) * (1 - p (k + 1) * p (k + 2)) * (1 - p (k + 3) * p (k + 4)) * (1 - p (k + 5) * p (k + 6)) := by
      let e6 : ((Bool × Bool) × (Bool × Bool) × (Bool × Bool)) ≃ ((Bool × Bool) × (Bool × Bool)) × (Bool × Bool) :=
        { toFun := fun ⟨⟨b1, b2⟩, ⟨b3, b4⟩, ⟨b5, b6⟩⟩ => (((b2, b3), (b4, b5)), (b1, b6))
          invFun := fun ⟨⟨⟨b2, b3⟩, ⟨b4, b5⟩⟩, ⟨b1, b6⟩⟩ => ((b1, b2), (b3, b4), (b5, b6))
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩ => rfl }
      rw [← Equiv.sum_comp e6, Fintype.sum_prod_type]
      have hfac (a b c : Bool × Bool) :
          (∏ j : Fin 7, if e7 (false, e6 (a, b, c)) j then p (k + j) else 1 - p (k + j)) *
          ((if !e7 (false, e6 (a, b, c)) 0 then
              (if e7 (false, e6 (a, b, c)) 1 && e7 (false, e6 (a, b, c)) 2 then (0 : ℝ) else 1) *
              (if e7 (false, e6 (a, b, c)) 3 && e7 (false, e6 (a, b, c)) 4 then 0 else 1) *
              (if e7 (false, e6 (a, b, c)) 5 && e7 (false, e6 (a, b, c)) 6 then 0 else 1) else 0) +
           (if e7 (false, e6 (a, b, c)) 0 then
              (if e7 (false, e6 (a, b, c)) 1 then 0 else 1) * (if e7 (false, e6 (a, b, c)) 6 then 0 else 1) *
              (if e7 (false, e6 (a, b, c)) 2 && e7 (false, e6 (a, b, c)) 3 then 0 else 1) *
              (if e7 (false, e6 (a, b, c)) 4 && e7 (false, e6 (a, b, c)) 5 then 0 else 1) else 0)) =
          (1 - p k) *
            ((if a.1 then p (k + 1) else 1 - p (k + 1)) * (if a.2 then p (k + 2) else 1 - p (k + 2)) * (if a.1 && a.2 then 0 else 1)) *
            ((if b.1 then p (k + 3) else 1 - p (k + 3)) * (if b.2 then p (k + 4) else 1 - p (k + 4)) * (if b.1 && b.2 then 0 else 1)) *
            ((if c.1 then p (k + 5) else 1 - p (k + 5)) * (if c.2 then p (k + 6) else 1 - p (k + 6)) * (if c.1 && c.2 then 0 else 1)) := by
        rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
        rw [Fin.prod_univ_seven]
        simp only [e6, e7, Equiv.coe_fn_mk, vec7_0, vec7_1, vec7_2, vec7_3, vec7_4, vec7_5, vec7_6,
          add_zero, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        exact (by intros; ring : ∀ (x0 x1 x2 x3 x4 x5 x6 y1 y2 y3 : ℝ),
          (x0 * x1 * x2 * x3 * x4 * x5 * x6) * (y1 * y2 * y3) =
          x0 * (x1 * x2 * y1) * (x3 * x4 * y2) * (x5 * x6 * y3)) _ _ _ _ _ _ _ _ _ _
      have hstep1 (a : Bool × Bool) :
          ∑ bc : (Bool × Bool) × (Bool × Bool),
            (∏ j : Fin 7, if e7 (false, e6 (a, bc)) j then p (k + j) else 1 - p (k + j)) *
            ((if !e7 (false, e6 (a, bc)) 0 then
                (if e7 (false, e6 (a, bc)) 1 && e7 (false, e6 (a, bc)) 2 then (0 : ℝ) else 1) *
                (if e7 (false, e6 (a, bc)) 3 && e7 (false, e6 (a, bc)) 4 then 0 else 1) *
                (if e7 (false, e6 (a, bc)) 5 && e7 (false, e6 (a, bc)) 6 then 0 else 1) else 0) +
             (if e7 (false, e6 (a, bc)) 0 then
                (if e7 (false, e6 (a, bc)) 1 then 0 else 1) * (if e7 (false, e6 (a, bc)) 6 then 0 else 1) *
                (if e7 (false, e6 (a, bc)) 2 && e7 (false, e6 (a, bc)) 3 then 0 else 1) *
                (if e7 (false, e6 (a, bc)) 4 && e7 (false, e6 (a, bc)) 5 then 0 else 1) else 0)) =
          (1 - p k) * (1 - p (k + 3) * p (k + 4)) * (1 - p (k + 5) * p (k + 6)) *
            ((if a.1 then p (k + 1) else 1 - p (k + 1)) * (if a.2 then p (k + 2) else 1 - p (k + 2)) * (if a.1 && a.2 then 0 else 1)) := by
        rw [Fintype.sum_prod_type]
        simp_rw [hfac, ← Finset.mul_sum, hsum2, ← Finset.sum_mul, ← Finset.mul_sum, hsum2]; ring
      simp_rw [hstep1, ← Finset.mul_sum, hsum2]; ring
    have hB1 : ∑ xy : ((Bool × Bool) × (Bool × Bool)) × (Bool × Bool),
        (∏ j : Fin 7, if e7 (true, xy) j then p (k + j) else 1 - p (k + j)) *
        ((if !e7 (true, xy) 0 then
            (if e7 (true, xy) 1 && e7 (true, xy) 2 then (0 : ℝ) else 1) *
            (if e7 (true, xy) 3 && e7 (true, xy) 4 then 0 else 1) *
            (if e7 (true, xy) 5 && e7 (true, xy) 6 then 0 else 1) else 0) +
         (if e7 (true, xy) 0 then
            (if e7 (true, xy) 1 then 0 else 1) * (if e7 (true, xy) 6 then 0 else 1) *
            (if e7 (true, xy) 2 && e7 (true, xy) 3 then 0 else 1) *
            (if e7 (true, xy) 4 && e7 (true, xy) 5 then 0 else 1) else 0)) =
        p k * (1 - p (k + 1)) * (1 - p (k + 6)) * (1 - p (k + 2) * p (k + 3)) * (1 - p (k + 4) * p (k + 5)) := by
      have hfac (a b y : Bool × Bool) :
          (∏ j : Fin 7, if e7 (true, (a, b), y) j then p (k + j) else 1 - p (k + j)) *
          ((if !e7 (true, (a, b), y) 0 then
              (if e7 (true, (a, b), y) 1 && e7 (true, (a, b), y) 2 then (0 : ℝ) else 1) *
              (if e7 (true, (a, b), y) 3 && e7 (true, (a, b), y) 4 then 0 else 1) *
              (if e7 (true, (a, b), y) 5 && e7 (true, (a, b), y) 6 then 0 else 1) else 0) +
           (if e7 (true, (a, b), y) 0 then
              (if e7 (true, (a, b), y) 1 then 0 else 1) * (if e7 (true, (a, b), y) 6 then 0 else 1) *
              (if e7 (true, (a, b), y) 2 && e7 (true, (a, b), y) 3 then 0 else 1) *
              (if e7 (true, (a, b), y) 4 && e7 (true, (a, b), y) 5 then 0 else 1) else 0)) =
          p k *
            ((if a.1 then p (k + 2) else 1 - p (k + 2)) * (if a.2 then p (k + 3) else 1 - p (k + 3)) * (if a.1 && a.2 then 0 else 1)) *
            ((if b.1 then p (k + 4) else 1 - p (k + 4)) * (if b.2 then p (k + 5) else 1 - p (k + 5)) * (if b.1 && b.2 then 0 else 1)) *
            ((if y.1 then p (k + 1) else 1 - p (k + 1)) * (if y.1 then 0 else 1) *
             (if y.2 then p (k + 6) else 1 - p (k + 6)) * (if y.2 then 0 else 1)) := by
        rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases y with ⟨y1, y2⟩
        rw [Fin.prod_univ_seven]
        simp only [e7, Equiv.coe_fn_mk, vec7_0, vec7_1, vec7_2, vec7_3, vec7_4, vec7_5, vec7_6,
          add_zero, Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact (by intros; ring : ∀ (x0 x1 x2 x3 x4 x5 x6 z1 z6 y23 y45 : ℝ),
          (x0 * x1 * x2 * x3 * x4 * x5 * x6) * (z1 * z6 * y23 * y45) =
          x0 * (x2 * x3 * y23) * (x4 * x5 * y45) * (x1 * z1 * x6 * z6)) _ _ _ _ _ _ _ _ _ _ _
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [hfac, ← Finset.mul_sum, hsum00, ← Finset.sum_mul, ← Finset.mul_sum, hsum2, ← Finset.sum_mul, ← Finset.mul_sum, hsum2]; ring
    rw [hB0, hB1, add_comm]
  have hH_le : ∏ i : Fin 7, p i =
      p k * (p (k + 1) * p (k + 2) * p (k + 3) * p (k + 4) * p (k + 5) * p (k + 6)) := by
    let eA : Fin 7 ≃ Fin 7 :=
      { toFun := fun j => k + j, invFun := fun j => j - k,
        left_inv := fun j => by simp, right_inv := fun j => by simp }
    rw [← Equiv.prod_comp eA, Fin.prod_univ_seven]
    simp only [eA, Equiv.coe_fn_mk, add_zero]; ring
  have hprod_le : (∏ i : Fin 7, p i) *
      ((1 - p k) * (1 - p (k + 1) * p (k + 2)) * (1 - p (k + 3) * p (k + 4)) * (1 - p (k + 5) * p (k + 6)) +
       p k * (1 - p (k + 1)) * (1 - p (k + 6)) * (1 - p (k + 2) * p (k + 3)) * (1 - p (k + 4) * p (k + 5))) ≤
      (4 * p k - 3 * p k ^ 2) / 256 := by
    rw [hH_le]
    have hp0 (i : Fin 7) := (hp i).1; have hp1 (i : Fin 7) := (hp i).2
    have t1 : (p (k + 1) * p (k + 2) * (1 - p (k + 1) * p (k + 2))) *
        (p (k + 3) * p (k + 4) * (1 - p (k + 3) * p (k + 4))) *
        (p (k + 5) * p (k + 6) * (1 - p (k + 5) * p (k + 6))) ≤ 1 / 64 := by
      have m1 := mul_le_mul (pq_le_quarter (x := p (k + 1) * p (k + 2)))
        (pq_le_quarter (x := p (k + 3) * p (k + 4)))
        (mul_nonneg (mul_nonneg (hp0 _) (hp0 _)) (sub_nonneg.mpr (mul_le_one₀ (hp1 _) (hp0 _) (hp1 _)))) (by norm_num)
      have m2 := mul_le_mul m1 (pq_le_quarter (x := p (k + 5) * p (k + 6)))
        (mul_nonneg (mul_nonneg (hp0 _) (hp0 _)) (sub_nonneg.mpr (mul_le_one₀ (hp1 _) (hp0 _) (hp1 _)))) (by norm_num)
      linarith only [m2]
    have t2 : (p (k + 1) * (1 - p (k + 1))) * (p (k + 6) * (1 - p (k + 6))) *
        (p (k + 2) * p (k + 3) * (1 - p (k + 2) * p (k + 3))) *
        (p (k + 4) * p (k + 5) * (1 - p (k + 4) * p (k + 5))) ≤ 1 / 256 := by
      have m1 := mul_le_mul (pq_le_quarter (x := p (k + 1))) (pq_le_quarter (x := p (k + 6)))
        (mul_nonneg (hp0 _) (sub_nonneg.mpr (hp1 _))) (by norm_num)
      have m2 := mul_le_mul m1 (pq_le_quarter (x := p (k + 2) * p (k + 3)))
        (mul_nonneg (mul_nonneg (hp0 _) (hp0 _)) (sub_nonneg.mpr (mul_le_one₀ (hp1 _) (hp0 _) (hp1 _)))) (by norm_num)
      have m3 := mul_le_mul m2 (pq_le_quarter (x := p (k + 4) * p (k + 5)))
        (mul_nonneg (mul_nonneg (hp0 _) (hp0 _)) (sub_nonneg.mpr (mul_le_one₀ (hp1 _) (hp0 _) (hp1 _)))) (by norm_num)
      linarith only [m3]
    have hrew : (p k * (p (k + 1) * p (k + 2) * p (k + 3) * p (k + 4) * p (k + 5) * p (k + 6))) *
        ((1 - p k) * (1 - p (k + 1) * p (k + 2)) * (1 - p (k + 3) * p (k + 4)) * (1 - p (k + 5) * p (k + 6)) +
         p k * (1 - p (k + 1)) * (1 - p (k + 6)) * (1 - p (k + 2) * p (k + 3)) * (1 - p (k + 4) * p (k + 5))) =
        p k * (1 - p k) * ((p (k + 1) * p (k + 2) * (1 - p (k + 1) * p (k + 2))) *
          (p (k + 3) * p (k + 4) * (1 - p (k + 3) * p (k + 4))) *
          (p (k + 5) * p (k + 6) * (1 - p (k + 5) * p (k + 6)))) +
        p k ^ 2 * ((p (k + 1) * (1 - p (k + 1))) * (p (k + 6) * (1 - p (k + 6))) *
          (p (k + 2) * p (k + 3) * (1 - p (k + 2) * p (k + 3))) *
          (p (k + 4) * p (k + 5) * (1 - p (k + 4) * p (k + 5)))) := by ring
    have a1 := mul_le_mul_of_nonneg_left t1 (mul_nonneg (hp0 k) (sub_nonneg.mpr (hp1 k)))
    have a2 := mul_le_mul_of_nonneg_left t2 (sq_nonneg (p k))
    linarith only [hrew, a1, a2]
  have hHn : 0 ≤ ∏ i : Fin 7, p i := Finset.prod_nonneg fun i _ => (hp i).1
  exact (mul_le_mul_of_nonneg_left hT_le hHn).trans hprod_le

private lemma c7_tree_lo {a b c d e x y : ℝ}
    (ha : a ∈ Set.Icc (9 / 20 : ℝ) (22 / 25)) (hb : b ∈ Set.Icc (9 / 20 : ℝ) (22 / 25))
    (hc : c ∈ Set.Icc (9 / 20 : ℝ) (22 / 25)) (hd : d ∈ Set.Icc (9 / 20 : ℝ) (22 / 25))
    (he : e ∈ Set.Icc (9 / 20 : ℝ) (22 / 25)) (hx : x ∈ Set.Icc (9 / 20 : ℝ) (22 / 25))
    (hy : y ∈ Set.Icc (9 / 20 : ℝ) (22 / 25))
    (hord : (1 - b) * d * (1 - e) * (1 - a * c) ≤ (1 - c) * (1 - d) * e * (1 - a * b))
    (hcle : c ≤ 133 / 200) :
    a * b * c * d * e *
      ((1 - d) * (1 - e) * (1 - a * (b + c - b * c)) * (x * y * (1 - x * y)) +
       (1 - b) * d * (1 - e) * (1 - a * c) * (x * (1 - x) * y) +
       (1 - c) * (1 - d) * e * (1 - a * b) * (x * y * (1 - y)) +
       (1 - b) * (1 - c) * d * e * (x * (1 - x) * y * (1 - y))) ≤ 47 / 10000 := by
  have ha_lo := ha.1; have ha_hi := ha.2
  have hb_lo := hb.1; have hb_hi := hb.2
  have hc_lo := hc.1; have hc_hi := hc.2
  by_cases hble : b ≤ (133 / 200)
  · by_cases hale : a ≤ (133 / 200)
    · go_leaf (9/20) (133/200) (9/20) (133/200) (9/20) (133/200) (1/4) (1/4) (161/5000) (13/2500) (143/10000) (13/5000) (97/10000) (11/2500)
    · by_cases hc' : c ≤ (223 / 400)
      · go_leaf (133/200) (22/25) (9/20) (133/200) (9/20) (223/400) (1/4) (1/4) (69/2500) (51/10000) (147/10000) (7/2000) (17/2000) (49/10000)
      · go_leaf (133/200) (22/25) (9/20) (133/200) (223/400) (133/200) (1/4) (2467/10000) (629/20000) (529/100000) (723/50000) (17/5000) (473/50000) (473/100000)
  · by_cases hale : a ≤ (133 / 200)
    · by_cases hc' : c ≤ (223 / 400)
      · go_leaf (9/20) (133/200) (133/200) (22/25) (9/20) (223/400) (8911/40000) (1/4) (3459/100000) (523/125000) (16201/1000000) (463/200000) (4919/500000) (2363/500000)
      · by_cases hb' : b ≤ (309 / 400)
        · go_leaf (9/20) (133/200) (133/200) (309/400) (223/400) (133/200) (557/2500) (2467/10000) (9/250) (23/5000) (147/10000) (23/10000) (13/1250) (11/2500)
        · go_leaf (9/20) (133/200) (309/400) (22/25) (223/400) (133/200) (879/5000) (2467/10000) (99/2500) (37/10000) (3/200) (19/10000) (11/1000) (43/10000)
    · by_cases hc' : c ≤ (223 / 400)
      · by_cases hb' : b ≤ (309 / 400)
        · go_leaf (133/200) (22/25) (133/200) (309/400) (9/20) (223/400) (557/2500) (1/4) (151/5000) (23/5000) (3/200) (31/10000) (9/1000) (3/625)
        · go_leaf (133/200) (22/25) (309/400) (22/25) (9/20) (223/400) (879/5000) (1/4) (161/5000) (9/2500) (151/10000) (1/400) (91/10000) (23/5000)
      · by_cases hb' : b ≤ (309 / 400)
        · go_leaf (133/200) (22/25) (133/200) (309/400) (223/400) (133/200) (11139/50000) (2467/10000) (3469/100000) (59/12500) (1473/100000) (303/100000) (251/25000) (29/6250)
        · go_leaf (133/200) (22/25) (309/400) (22/25) (223/400) (133/200) (879/5000) (2467/10000) (187/5000) (19/5000) (149/10000) (3/1250) (21/2000) (9/2000)

private lemma c7_tree_hi {a b c d e x y : ℝ}
    (ha : a ∈ Set.Icc (9 / 20 : ℝ) (22 / 25)) (hb : b ∈ Set.Icc (9 / 20 : ℝ) (22 / 25))
    (hc : c ∈ Set.Icc (9 / 20 : ℝ) (22 / 25)) (hd : d ∈ Set.Icc (9 / 20 : ℝ) (22 / 25))
    (he : e ∈ Set.Icc (9 / 20 : ℝ) (22 / 25)) (hx : x ∈ Set.Icc (9 / 20 : ℝ) (22 / 25))
    (hy : y ∈ Set.Icc (9 / 20 : ℝ) (22 / 25))
    (hord : (1 - b) * d * (1 - e) * (1 - a * c) ≤ (1 - c) * (1 - d) * e * (1 - a * b))
    (hcgt : ¬ c ≤ 133 / 200) :
    a * b * c * d * e *
      ((1 - d) * (1 - e) * (1 - a * (b + c - b * c)) * (x * y * (1 - x * y)) +
       (1 - b) * d * (1 - e) * (1 - a * c) * (x * (1 - x) * y) +
       (1 - c) * (1 - d) * e * (1 - a * b) * (x * y * (1 - y)) +
       (1 - b) * (1 - c) * d * e * (x * (1 - x) * y * (1 - y))) ≤ 47 / 10000 := by
  have ha_lo := ha.1; have ha_hi := ha.2
  have hb_lo := hb.1; have hb_hi := hb.2
  have hc_lo := hc.1; have hc_hi := hc.2
  by_cases hble : b ≤ (133 / 200)
  · go_leaf (9/20) (22/25) (9/20) (133/200) (133/200) (22/25) (1/4) (557/2500) (81/2000) (59/10000) (131/10000) (31/10000) (119/10000) (43/10000)
  · by_cases hale : a ≤ (133 / 200)
    · by_cases hc' : c ≤ (309 / 400)
      · by_cases hb' : b ≤ (309 / 400)
        · go_leaf (9/20) (133/200) (133/200) (309/400) (133/200) (309/400) (557/2500) (557/2500) (407/10000) (49/10000) (133/10000) (21/10000) (29/2500) (1/250)
        · go_leaf (9/20) (133/200) (309/400) (22/25) (133/200) (309/400) (879/5000) (557/2500) (451/10000) (39/10000) (27/2000) (17/10000) (31/2500) (39/10000)
      · go_leaf (9/20) (133/200) (133/200) (22/25) (309/400) (22/25) (557/2500) (879/5000) (51/1000) (1/200) (57/5000) (17/10000) (71/5000) (17/5000)
    · by_cases hc' : c ≤ (309 / 400)
      · by_cases hb' : b ≤ (309 / 400)
        · go_leaf (133/200) (22/25) (133/200) (309/400) (133/200) (309/400) (557/2500) (557/2500) (97/2500) (49/10000) (67/5000) (7/2500) (7/625) (43/10000)
        · go_leaf (133/200) (22/25) (309/400) (22/25) (133/200) (309/400) (879/5000) (557/2500) (211/5000) (39/10000) (27/2000) (11/5000) (117/10000) (41/10000)
      · go_leaf (133/200) (22/25) (133/200) (22/25) (309/400) (22/25) (557/2500) (879/5000) (19/400) (49/10000) (57/5000) (11/5000) (133/10000) (9/2500)

/-- All-AND 7-cycle polynomial bound: `H * T ≤ 47 / 10000` on `[0, 1]⁷`. -/
lemma c7_aaaaa_bound (p : Fin 7 → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    (∏ i : Fin 7, p i) *
      (∑ z : Fin 7 → Bool, (∏ i : Fin 7, if z i then p i else 1 - p i) *
        (if (∏ i : Fin 7, if z i && z (i + 1) then (0 : ℝ) else 1) = 1 then 1 else 0)) ≤ 47 / 10000 := by
  have hsplit_any := c7_split_any p hp
  by_cases hbox : ∀ i : Fin 7, p i ∈ Set.Icc (9 / 20 : ℝ) (22 / 25)
  · -- Exact 4-term split on `(d, e) = (p 2, p 5)` with cycle `(a, b, d, x, y, e, c) = (p 0, p 1, p 2, p 3, p 4, p 5, p 6)`.
    have hexact (a b c d e x y : ℝ)
        (hpa : p 0 = a) (hpb : p 1 = b) (hpc : p 6 = c) (hpd : p 2 = d) (hpe : p 5 = e)
        (hpx : p 3 = x) (hpy : p 4 = y) :
        (∏ i : Fin 7, p i) *
          (∑ z : Fin 7 → Bool, (∏ i : Fin 7, if z i then p i else 1 - p i) *
            (if (∏ i : Fin 7, if z i && z (i + 1) then (0 : ℝ) else 1) = 1 then 1 else 0)) =
        a * b * c * d * e *
          ((1 - d) * (1 - e) * (1 - a * (b + c - b * c)) * (x * y * (1 - x * y)) +
           (1 - b) * d * (1 - e) * (1 - a * c) * (x * (1 - x) * y) +
           (1 - c) * (1 - d) * e * (1 - a * b) * (x * y * (1 - y)) +
           (1 - b) * (1 - c) * d * e * (x * (1 - x) * y * (1 - y))) := by
      let e7 : ((Bool × Bool) × (Bool × Bool × Bool) × (Bool × Bool)) ≃ (Fin 7 → Bool) :=
        { toFun := fun ⟨⟨b2, b5⟩, ⟨b0, b1, b6⟩, ⟨b3, b4⟩⟩ => vec7 b0 b1 b2 b3 b4 b5 b6
          invFun := fun w => ((w 2, w 5), (w 0, w 1, w 6), (w 3, w 4))
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩, ⟨_, _⟩⟩ => rfl
          right_inv := fun w => funext fun i => by fin_cases i <;> rfl }
      rw [Fin.prod_univ_seven, ← Equiv.sum_comp e7, Fintype.sum_prod_type]
      have hmid (d' e' : Bool) :
          ∑ u : Bool × Bool × Bool, ∑ v : Bool × Bool,
            (∏ i : Fin 7, if e7 ((d', e'), u, v) i then p i else 1 - p i) *
            (if (∏ i : Fin 7, if e7 ((d', e'), u, v) i && e7 ((d', e'), u, v) (i + 1) then (0 : ℝ) else 1) = 1 then 1 else 0) =
          (if d' then d else 1 - d) * (if e' then e else 1 - e) *
            (∑ u : Bool × Bool × Bool,
              (if u.1 then a else 1 - a) * (if u.2.1 then b else 1 - b) * (if u.2.2 then c else 1 - c) *
              (if (!(u.2.2 && u.1) && !(u.1 && u.2.1) && !(u.2.1 && d') && !(e' && u.2.2)) then (1 : ℝ) else 0)) *
            (∑ v : Bool × Bool,
              (if v.1 then x else 1 - x) * (if v.2 then y else 1 - y) *
              (if (!(d' && v.1) && !(v.1 && v.2) && !(v.2 && e')) then (1 : ℝ) else 0)) := by
        rw [Finset.mul_sum (s := Finset.univ) (a := (if d' then d else 1 - d) * (if e' then e else 1 - e)),
          Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro ⟨b0, b1, b6⟩ _
        apply Finset.sum_congr rfl; intro ⟨b3, b4⟩ _
        have hmu : (∏ i : Fin 7, if e7 ((d', e'), (b0, b1, b6), (b3, b4)) i then p i else 1 - p i) =
            (if d' then d else 1 - d) * (if e' then e else 1 - e) *
            ((if b0 then a else 1 - a) * (if b1 then b else 1 - b) * (if b6 then c else 1 - c)) *
            ((if b3 then x else 1 - x) * (if b4 then y else 1 - y)) := by
          rw [Fin.prod_univ_seven]
          simp only [e7, Equiv.coe_fn_mk, vec7_0, vec7_1, vec7_2, vec7_3, vec7_4, vec7_5, vec7_6,
            hpa, hpb, hpc, hpd, hpe, hpx, hpy]; ring
        have hind : (if (∏ i : Fin 7, if e7 ((d', e'), (b0, b1, b6), (b3, b4)) i && e7 ((d', e'), (b0, b1, b6), (b3, b4)) (i + 1) then (0 : ℝ) else 1) = 1 then (1 : ℝ) else 0) =
            (if (!(b6 && b0) && !(b0 && b1) && !(b1 && d') && !(e' && b6)) then (1 : ℝ) else 0) *
            (if (!(d' && b3) && !(b3 && b4) && !(b4 && e')) then (1 : ℝ) else 0) := by
          rw [Fin.prod_univ_seven]
          have h01 : (0 : Fin 7) + 1 = 1 := rfl
          have h12 : (1 : Fin 7) + 1 = 2 := rfl
          have h23 : (2 : Fin 7) + 1 = 3 := rfl
          have h34 : (3 : Fin 7) + 1 = 4 := rfl
          have h45 : (4 : Fin 7) + 1 = 5 := rfl
          have h56 : (5 : Fin 7) + 1 = 6 := rfl
          have h60 : (6 : Fin 7) + 1 = 0 := rfl
          simp only [e7, Equiv.coe_fn_mk, h01, h12, h23, h34, h45, h56, h60,
            vec7_0, vec7_1, vec7_2, vec7_3, vec7_4, vec7_5, vec7_6]
          cases b0 <;> cases b1 <;> cases d' <;> cases b3 <;> cases b4 <;> cases e' <;> cases b6 <;> norm_num
        rw [hmu, hind]; ring
      have hmid' (d' e' : Bool) :
          ∑ uv : (Bool × Bool × Bool) × (Bool × Bool),
            (∏ i : Fin 7, if e7 ((d', e'), uv) i then p i else 1 - p i) *
            (if (∏ i : Fin 7, if e7 ((d', e'), uv) i && e7 ((d', e'), uv) (i + 1) then (0 : ℝ) else 1) = 1 then 1 else 0) =
          (if d' then d else 1 - d) * (if e' then e else 1 - e) *
            (∑ u : Bool × Bool × Bool,
              (if u.1 then a else 1 - a) * (if u.2.1 then b else 1 - b) * (if u.2.2 then c else 1 - c) *
              (if (!(u.2.2 && u.1) && !(u.1 && u.2.1) && !(u.2.1 && d') && !(e' && u.2.2)) then (1 : ℝ) else 0)) *
            (∑ v : Bool × Bool,
              (if v.1 then x else 1 - x) * (if v.2 then y else 1 - y) *
              (if (!(d' && v.1) && !(v.1 && v.2) && !(v.2 && e')) then (1 : ℝ) else 0)) := by
        rw [Fintype.sum_prod_type]; exact hmid d' e'
      rw [Fintype.sum_prod_type]
      simp_rw [hmid']
      rw [Fintype.sum_bool, Fintype.sum_bool]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte,
        Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false,
        hpa, hpb, hpc, hpd, hpe, hpx, hpy]
      ring
    -- Use `hord` symmetry: swap `(b, d, x) ↔ (c, e, y)` if needed!
    have hrun {a b c d e x y : ℝ}
        (ha : a ∈ Set.Icc (9 / 20 : ℝ) (22 / 25)) (hb : b ∈ Set.Icc (9 / 20 : ℝ) (22 / 25))
        (hc : c ∈ Set.Icc (9 / 20 : ℝ) (22 / 25)) (hd : d ∈ Set.Icc (9 / 20 : ℝ) (22 / 25))
        (he : e ∈ Set.Icc (9 / 20 : ℝ) (22 / 25)) (hx : x ∈ Set.Icc (9 / 20 : ℝ) (22 / 25))
        (hy : y ∈ Set.Icc (9 / 20 : ℝ) (22 / 25))
        (hord : (1 - b) * d * (1 - e) * (1 - a * c) ≤ (1 - c) * (1 - d) * e * (1 - a * b)) :
        a * b * c * d * e *
          ((1 - d) * (1 - e) * (1 - a * (b + c - b * c)) * (x * y * (1 - x * y)) +
           (1 - b) * d * (1 - e) * (1 - a * c) * (x * (1 - x) * y) +
           (1 - c) * (1 - d) * e * (1 - a * b) * (x * y * (1 - y)) +
           (1 - b) * (1 - c) * d * e * (x * (1 - x) * y * (1 - y))) ≤ 47 / 10000 := by
      by_cases hcle : c ≤ 133 / 200
      · exact c7_tree_lo ha hb hc hd he hx hy hord hcle
      · exact c7_tree_hi ha hb hc hd he hx hy hord hcle
    rw [hexact (p 0) (p 1) (p 6) (p 2) (p 5) (p 3) (p 4) rfl rfl rfl rfl rfl rfl rfl]
    by_cases hord : (1 - p 1) * p 2 * (1 - p 5) * (1 - p 0 * p 6) ≤ (1 - p 6) * (1 - p 2) * p 5 * (1 - p 0 * p 1)
    · exact hrun (hbox 0) (hbox 1) (hbox 6) (hbox 2) (hbox 5) (hbox 3) (hbox 4) hord
    · have hord' : (1 - p 6) * p 5 * (1 - p 2) * (1 - p 0 * p 1) ≤ (1 - p 1) * (1 - p 5) * p 2 * (1 - p 0 * p 6) := by
        have h := le_of_not_ge hord
        have e1 : (1 - p 6) * p 5 * (1 - p 2) * (1 - p 0 * p 1) = (1 - p 6) * (1 - p 2) * p 5 * (1 - p 0 * p 1) := by ring
        have e2 : (1 - p 1) * (1 - p 5) * p 2 * (1 - p 0 * p 6) = (1 - p 1) * p 2 * (1 - p 5) * (1 - p 0 * p 6) := by ring
        linarith only [h, e1, e2]
      have hswap := hrun (hbox 0) (hbox 6) (hbox 1) (hbox 5) (hbox 2) (hbox 4) (hbox 3) hord'
      have heq : p 0 * p 1 * p 6 * p 2 * p 5 *
          ((1 - p 2) * (1 - p 5) * (1 - p 0 * (p 1 + p 6 - p 1 * p 6)) * (p 3 * p 4 * (1 - p 3 * p 4)) +
           (1 - p 1) * p 2 * (1 - p 5) * (1 - p 0 * p 6) * (p 3 * (1 - p 3) * p 4) +
           (1 - p 6) * (1 - p 2) * p 5 * (1 - p 0 * p 1) * (p 3 * p 4 * (1 - p 4)) +
           (1 - p 1) * (1 - p 6) * p 2 * p 5 * (p 3 * (1 - p 3) * p 4 * (1 - p 4))) =
        p 0 * p 6 * p 1 * p 5 * p 2 *
          ((1 - p 5) * (1 - p 2) * (1 - p 0 * (p 6 + p 1 - p 6 * p 1)) * (p 4 * p 3 * (1 - p 4 * p 3)) +
           (1 - p 6) * p 5 * (1 - p 2) * (1 - p 0 * p 1) * (p 4 * (1 - p 4) * p 3) +
           (1 - p 1) * (1 - p 5) * p 2 * (1 - p 0 * p 6) * (p 4 * p 3 * (1 - p 3)) +
           (1 - p 6) * (1 - p 1) * p 5 * p 2 * (p 4 * (1 - p 4) * p 3 * (1 - p 3))) := by ring
      rwa [heq]
  · push Not at hbox
    obtain ⟨k, hk⟩ := hbox
    refine (hsplit_any k).trans ?_
    by_cases hl : p k < 9 / 20
    · have hid : (47 / 10000 : ℝ) - (4 * p k - 3 * p k ^ 2) / 256 =
          (9 / 20 - p k) * (4 - 3 * (p k + 9 / 20)) / 256 + 107 / 2560000 := by ring
      have hnn := mul_nonneg (show 0 ≤ 9 / 20 - p k by linarith only [hl])
        (show 0 ≤ 4 - 3 * (p k + 9 / 20) by linarith only [hl])
      linarith only [hid, hnn]
    · have hr : 22 / 25 < p k := by
        by_contra! hle; exact hk ⟨le_of_not_gt hl, hle⟩
      have hid : (47 / 10000 : ℝ) - (4 * p k - 3 * p k ^ 2) / 256 =
          (p k - 22 / 25) * (3 * (p k + 22 / 25) - 4) / 256 + 1 / 40000 := by ring
      have hnn := mul_nonneg (show 0 ≤ p k - 22 / 25 by linarith only [hr])
        (show 0 ≤ 3 * (p k + 22 / 25) - 4 by linarith only [hr])
      linarith only [hid, hnn]

set_option maxHeartbeats 1600000 in
/-- Any `C₇` 7-player profile scores strictly below `w_2 = max groupPairsValues 2`. -/
theorem c7_floorPay_lt (p : Seven.Bias) (t : Seven.Tab) (hc7 : IsC7 p) {w : ℝ}
    (hw : IsGreatest (groupPairsValues 2) w) :
    min (headPoly p t) (tailPoly p t) < w := by
  classical
  obtain ⟨v, hv_inj, hadj⟩ := hc7
  let pair (i : Fin 7) : Die 7 := ⟨{v i, v (i + 1)}, Finset.card_pair fun h => by
    have := hv_inj h; fin_cases i <;> simp at this⟩
  have hpair_inj : Function.Injective pair := by
    intro i j h
    have heq : ({v i, v (i + 1)} : Finset (Fin 7)) = {v j, v (j + 1)} := congrArg Subtype.val h
    have hi : v i ∈ ({v j, v (j + 1)} : Finset (Fin 7)) := by rw [← heq]; simp
    have hi1 : v (i + 1) ∈ ({v j, v (j + 1)} : Finset (Fin 7)) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi1
    rcases hi with h1 | h1 <;> rcases hi1 with h2 | h2
    · exact hv_inj h1
    · exact hv_inj h1
    · have e1 := hv_inj h1; have e2 := hv_inj h2
      exfalso; revert e1 e2; fin_cases i <;> fin_cases j <;> decide
    · have e1 := hv_inj h1; have e2 := hv_inj h2
      exfalso; revert e1 e2; fin_cases i <;> fin_cases j <;> decide
  let E : Finset (Die 7) := Finset.univ.image pair
  have hcovE : BinaryReduction.Sparse.Covers E := fun x => by
    have hx : x ∈ Finset.univ.image v := by
      have : (Finset.univ.image v).card = 7 := by rw [Finset.card_image_of_injective _ hv_inj]; simp
      have := Finset.eq_univ_of_card _ this; rw [this]; exact Finset.mem_univ x
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨pair i, Finset.mem_image_of_mem pair (Finset.mem_univ i), by simp [pair]⟩
  have hcov : ∀ d ∈ liveIn p Finset.univ, ∃ dm ∈ E, dm.val.image id = d.val := by
    intro d hd
    have hdl := (Finset.mem_filter.mp hd).1
    obtain ⟨x, y, hxy, hdeq⟩ := Finset.card_eq_two.mp d.property
    have hbij : (Finset.univ.image v) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injective _ hv_inj]; simp)
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hbij.symm ▸ Finset.mem_univ x)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hbij.symm ▸ Finset.mem_univ y)
    have h1 := (hadj i j).mp ⟨d, hdl, by rw [hdeq]; simp, by rw [hdeq]; simp, hxy⟩
    rcases h1 with rfl | rfl
    · exact ⟨pair i, Finset.mem_image_of_mem pair (Finset.mem_univ i), by simp [pair, hdeq]⟩
    · exact ⟨pair j, Finset.mem_image_of_mem pair (Finset.mem_univ j), by simp [pair, hdeq, Finset.pair_comm]⟩
  obtain ⟨q, t7, ht7, hlive7, hH_le, hT_le⟩ :=
    reduce_to_binK p t id Function.injective_id (by simp) E hcovE hcov
  have hcol_H : headPoly p t ≤ headPoly q t7 := by
    simpa [col, unanimous, headPoly, avg, face] using hH_le
  have hcol_T : tailPoly p t ≤ tailPoly q t7 := by
    simpa [col, unanimous, tailPoly, avg, face] using hT_le
  -- Extract binary monotone gates `g : Fin 7 → Bool → Bool → Bool` on the 7 cycle edges!
  obtain ⟨z0, hz0, _⟩ := avg_pos (p := q) (g := fun _ => 1) (by rw [avg_one]; exact zero_lt_one)
  let base (b : Fin 7 → Bool) : Outcome 7 := fun d =>
    if h : ∃ i : Fin 7, pair i = d then b h.choose else z0 d
  let g (i : Fin 7) (x y : Bool) : Bool :=
    decide ((t7 (v i) fun d => base (Function.update (Function.update (fun _ => false) (i + 6) x) i y) d.val : ℝ) = 1)
  have hbase_p (b : Fin 7 → Bool) (i : Fin 7) : base b (pair i) = b i := by
    dsimp only [base]; rw [dif_pos (⟨i, rfl⟩ : ∃ j, pair j = pair i)]; congr 1
    exact hpair_inj (Exists.choose_spec (⟨i, rfl⟩ : ∃ j, pair j = pair i))
  have hbase_out (b : Fin 7 → Bool) (d : Die 7) (hd : d ∉ E) : base b d = z0 d := by
    dsimp only [base]; rw [dif_neg fun ⟨i, hi⟩ => hd (hi ▸ Finset.mem_image_of_mem pair (Finset.mem_univ i))]
  have hinc (i j : Fin 7) (hm : v i ∈ (pair j).val) : j = i + 6 ∨ j = i := by
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · exact .inr (hv_inj h).symm
    · have e := hv_inj h; left; revert e; fin_cases i <;> fin_cases j <;> decide
  have hg_mono (i : Fin 7) : ∀ a a' b b', (a = true → a' = true) → (b = true → b' = true) →
      g i a b = true → g i a' b' = true := fun a a' b b' ha hb hg => by
    simp only [g, decide_eq_true_eq] at hg ⊢
    have hne : i + 6 ≠ i := by fin_cases i <;> decide
    have hm := @ht7.1 (v i) (fun d => base (Function.update (Function.update (fun _ => false) (i + 6) a) i b) d.val)
      (fun d => base (Function.update (Function.update (fun _ => false) (i + 6) a') i b') d.val) (fun d => by
      by_cases h : ∃ j : Fin 7, pair j = d.val
      · simp only [base, h, ↓reduceDIte]
        have hj := hinc i h.choose ((Exists.choose_spec h).symm ▸ d.property)
        rcases hj with h6 | h0
        · rw [h6]; simp only [Function.update_of_ne hne, Function.update_self]
          cases a; · exact Bool.false_le _
          · rw [ha rfl]
        · rw [h0]; simp only [Function.update_self]
          cases b; · exact Bool.false_le _
          · rw [hb rfl]
      · simp only [base, h, ↓reduceDIte]; exact le_rfl)
    exact le_antisymm (t7 (v i) _).property.2 (hg ▸ hm)
  let pr : Fin 7 → ℝ := fun i => (q (pair i) : ℝ)
  have hpr (i : Fin 7) : pr i ∈ Set.Icc (0 : ℝ) 1 := (q (pair i)).property
  have hHT_eq (bl : Bool) :
      avg q (fun z => ∏ i : Fin 7, face bl (t7 i fun d => z d.val)) =
      ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) *
        ∏ i : Fin 7, if bl then (if g i (b (i + 6)) (b i) then (1 : ℝ) else 0)
                           else (if g i (b (i + 6)) (b i) then (0 : ℝ) else 1) := by
    have hstep := avg_eq_sum_over_edges E q (fun z => ∏ i : Fin 7, face bl (t7 i fun d => z d.val))
    rw [hstep]
    let eE : (Fin 7 → Bool) ≃ (E → Bool) :=
      { toFun := fun b d => b (Finset.mem_image.mp d.2).choose
        invFun := fun b i => b ⟨pair i, Finset.mem_image_of_mem pair (Finset.mem_univ i)⟩
        left_inv := fun b => funext fun i => by
          dsimp only; congr 1; exact hpair_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem pair (Finset.mem_univ i))).choose_spec.2)
        right_inv := fun b => funext fun ⟨d, hd⟩ => by
          dsimp only; congr 1; exact Subtype.ext ((Finset.mem_image.mp hd).choose_spec.2) }
    rw [← Equiv.sum_comp eE]
    apply Finset.sum_congr rfl; intro b _
    have hmu : (∏ d : E, prob (q d.1) (eE b d)) = ∏ i : Fin 7, if b i then pr i else 1 - pr i := by
      let eIdx : Fin 7 ≃ E :=
        { toFun := fun i => ⟨pair i, Finset.mem_image_of_mem pair (Finset.mem_univ i)⟩
          invFun := fun d => (Finset.mem_image.mp d.2).choose
          left_inv := fun i => hpair_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem pair (Finset.mem_univ i))).choose_spec.2)
          right_inv := fun d => Subtype.ext ((Finset.mem_image.mp d.2).choose_spec.2) }
      rw [← Equiv.prod_comp eIdx]
      apply Finset.prod_congr rfl; intro i _
      have hv : eE b (eIdx i) = b i := by
        dsimp only [eE, eIdx]; exact congrArg b (hpair_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem pair (Finset.mem_univ i))).choose_spec.2))
      change prob (q (pair i)) (eE b (eIdx i)) = _
      rw [hv]; cases b i <;> simp [prob, pr]
    let qB : Die 7 → I := fun d => if h : d ∈ E then (if eE b ⟨d, h⟩ then 1 else 0) else q d
    have hpure : avg qB (fun z => ∏ i : Fin 7, face bl (t7 i fun d => z d.val)) =
        ∏ i : Fin 7, if bl then (if g i (b (i + 6)) (b i) then (1 : ℝ) else 0)
                           else (if g i (b (i + 6)) (b i) then (0 : ℝ) else 1) := by
      have hc (z : Outcome 7) (hz : 0 < mass qB z) : z = base b := by
        funext d; by_cases hd : d ∈ E
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
          rw [hbase_p]; have hs := support.mp hz (pair i); dsimp only [qB] at hs; rw [dif_pos hd] at hs
          have hv : eE b ⟨pair i, hd⟩ = b i :=
            congrArg b (hpair_inj ((Finset.mem_image.mp hd).choose_spec.2))
          rw [hv] at hs; cases hb : b i <;> cases hz' : z (pair i) <;> simp [hb, hz', prob] at hs ⊢
        · rw [hbase_out _ d hd]; have hs := support.mp hz d; dsimp only [qB] at hs; rw [dif_neg hd] at hs
          have hdead : d ∉ live q := fun hl => hd (hlive7 hl); rw [mem_live] at hdead; push Not at hdead
          rcases (q d).property.1.eq_or_lt with h0 | h0
          · have h0' : z0 d = false := by have h' := support.mp hz0 d; cases h : z0 d <;> simp [h, prob, ← h0] at h' ⊢
            have h' : z d = false := by cases h : z d <;> simp [h, prob, ← h0] at hs ⊢
            rw [h', h0']
          · have h1 : (q d : ℝ) = 1 := le_antisymm (q d).property.2 (hdead h0)
            have h0' : z0 d = true := by have h' := support.mp hz0 d; cases h : z0 d <;> simp [h, prob, h1] at h' ⊢
            have h' : z d = true := by cases h : z d <;> simp [h, prob, h1] at hs ⊢
            rw [h', h0']
      change ∑ z, mass qB z * (∏ i : Fin 7, face bl (t7 i fun d => z d.val)) = _
      have hsum : ∑ z, mass qB z * (∏ i : Fin 7, face bl (t7 i fun d => z d.val)) =
          ∑ z, mass qB z * (∏ i : Fin 7, face bl (t7 i fun d => base b d.val)) :=
        Finset.sum_congr rfl fun z _ => by
          rcases (mass_good qB z).eq_or_lt with h0 | hp'
          · rw [← h0, zero_mul, zero_mul]
          · rw [hc z hp']
      rw [hsum, ← Finset.sum_mul, show ∑ z, mass qB z = 1 by simpa [avg] using avg_one qB, one_mul]
      rw [← Equiv.prod_comp (Equiv.ofBijective v (Finite.injective_iff_bijective.mp hv_inj))]
      apply Finset.prod_congr rfl; intro i _
      have heq_s : (fun d : SeenDie 7 (v i) => base b d.val) =
          (fun d : SeenDie 7 (v i) => base (Function.update (Function.update (fun _ => false) (i + 6) (b (i + 6))) i (b i)) d.val) := by
        funext d; dsimp only [base]; split_ifs with h
        · have hne : i + 6 ≠ i := by fin_cases i <;> decide
          rcases hinc i h.choose ((Exists.choose_spec h).symm ▸ d.property) with h6 | h0
          · rw [h6]; simp [Function.update_of_ne hne]
          · rw [h0]; simp
        · rfl
      have hfv : (t7 (v i) fun d => base b d.val : ℝ) = if g i (b (i + 6)) (b i) then 1 else 0 := by
        rw [heq_s]
        rcases ht7.2 (v i) (fun d => base (Function.update (Function.update (fun _ => false) (i + 6) (b (i + 6))) i (b i)) d.val) with h0 | h1
        · simp [g, h0]
        · simp [g, h1]
      change face bl (t7 (v i) fun d => base b d.val) = _
      cases bl <;> simp only [face, Bool.false_eq_true, ↓reduceIte, hfv] <;> split_ifs <;> norm_num
    rw [hmu, hpure]
  have hmul_eq : headPoly q t7 * tailPoly q t7 =
      (∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) * ∏ i : Fin 7, if g i (b (i + 6)) (b i) then (1 : ℝ) else 0) *
      (∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) * ∏ i : Fin 7, if g i (b (i + 6)) (b i) then (0 : ℝ) else 1) := by
    have h1 : headPoly q t7 =
        ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) *
          ∏ i : Fin 7, if g i (b (i + 6)) (b i) then (1 : ℝ) else 0 := by
      simpa [avg, headPoly, face] using hHT_eq true
    have h2 : tailPoly q t7 =
        ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) *
          ∏ i : Fin 7, if g i (b (i + 6)) (b i) then (0 : ℝ) else 1 := by
      simpa [avg, tailPoly, face] using hHT_eq false
    rw [h1, h2]
  -- Helper: evaluate a 4-independent-factor upper bound on `C₇` (`≤ 1/256 < 47/10000`).
  have hmu7_nn (b : Fin 7 → Bool) : 0 ≤ ∏ i : Fin 7, if b i then pr i else 1 - pr i :=
    Finset.prod_nonneg fun i _ => by cases b i <;> simp [(hpr i).1, sub_nonneg.mpr (hpr i).2]
  have hsum_single (k : Fin 7) (f : Bool → ℝ) :
      ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) * f (b k) =
      (1 - pr k) * f false + pr k * f true := by
    let eS : (Bool × ({i : Fin 7 // i ≠ k} → Bool)) ≃ (Fin 7 → Bool) :=
      { toFun := fun ⟨x, r⟩ i => if h : i = k then x else r ⟨i, h⟩
        invFun := fun b => (b k, fun i => b i.1)
        left_inv := fun ⟨x, r⟩ => Prod.ext (by simp) (funext fun ⟨i, hi⟩ => by simp [hi])
        right_inv := fun b => funext fun i => by by_cases h : i = k <;> simp [h] }
    rw [← Equiv.sum_comp eS, Fintype.sum_prod_type]
    have hs (x : Bool) : ∑ r : {i : Fin 7 // i ≠ k} → Bool,
        (∏ i : Fin 7, if eS (x, r) i then pr i else 1 - pr i) * f (eS (x, r) k) =
        (if x then pr k else 1 - pr k) * f x := by
      have hm (r : {i : Fin 7 // i ≠ k} → Bool) :
          (∏ i : Fin 7, if eS (x, r) i then pr i else 1 - pr i) =
          (if x then pr k else 1 - pr k) * ∏ i : {i : Fin 7 // i ≠ k}, (if r i then pr i.1 else 1 - pr i.1) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        congr 1; · simp [eS]
        · rw [← Finset.prod_coe_sort (Finset.univ.erase k)]
          let eE : {i : Fin 7 // i ≠ k} ≃ ↥(Finset.univ.erase k) :=
            { toFun := fun i => ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩⟩
              invFun := fun i => ⟨i.1, (Finset.mem_erase.mp i.2).1⟩
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          rw [← Equiv.prod_comp eE]; apply Finset.prod_congr rfl; intro ⟨i, hi⟩ _; simp [eE, eS, hi]
      simp_rw [show ∀ r, eS (x, r) k = x from fun _ => by simp [eS], hm, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      have hone : ∑ r : {i : Fin 7 // i ≠ k} → Bool, ∏ i : {i : Fin 7 // i ≠ k}, (if r i then pr i.1 else 1 - pr i.1) = 1 := by
        rw [← Fintype.prod_sum (fun (i : {i : Fin 7 // i ≠ k}) (b : Bool) => if b then pr i.1 else 1 - pr i.1)]
        apply Finset.prod_eq_one; intro i _; simp [Fintype.sum_bool]
      rw [hone, one_mul]
    rw [Fintype.sum_bool, hs false, hs true]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
  have hsum_pair_gen (S : Finset (Fin 7)) (F : (S → Bool) → ℝ) :
      ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) * F (fun i => b i.1) =
      ∑ a : S → Bool, (∏ i : S, if a i then pr i.1 else 1 - pr i.1) * F a := by
    let eS : ((S → Bool) × ({i : Fin 7 // i ∉ S} → Bool)) ≃ (Fin 7 → Bool) :=
      { toFun := fun ⟨a, r⟩ i => if h : i ∈ S then a ⟨i, h⟩ else r ⟨i, h⟩
        invFun := fun b => (fun i => b i.1, fun i => b i.1)
        left_inv := fun ⟨a, r⟩ => Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi]) (funext fun ⟨i, hi⟩ => by simp [hi])
        right_inv := fun b => funext fun i => by by_cases h : i ∈ S <;> simp [h] }
    rw [← Equiv.sum_comp eS, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    have hm (r : {i : Fin 7 // i ∉ S} → Bool) :
        (∏ i : Fin 7, if eS (a, r) i then pr i else 1 - pr i) =
        (∏ i : S, if a i then pr i.1 else 1 - pr i.1) *
        ∏ i : {i : Fin 7 // i ∉ S}, (if r i then pr i.1 else 1 - pr i.1) := by
      rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
      congr 1
      · rw [← Finset.prod_coe_sort S]; apply Finset.prod_congr rfl; intro ⟨i, hi⟩ _; simp [eS, hi]
      · rw [← Finset.prod_coe_sort (Finset.univ \ S)]
        let eC : {i : Fin 7 // i ∉ S} ≃ ↥(Finset.univ \ S) :=
          { toFun := fun i => ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, i.2⟩⟩
            invFun := fun i => ⟨i.1, (Finset.mem_sdiff.mp i.2).2⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [← Equiv.prod_comp eC]; apply Finset.prod_congr rfl; intro ⟨i, hi⟩ _; simp [eC, eS, hi]
    simp_rw [show ∀ r, (fun i : S => eS (a, r) i.1) = a from fun r => funext fun ⟨i, hi⟩ => by simp [eS, hi],
      hm, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    have hone : ∑ r : {i : Fin 7 // i ∉ S} → Bool, ∏ i : {i : Fin 7 // i ∉ S}, (if r i then pr i.1 else 1 - pr i.1) = 1 := by
      rw [← Fintype.prod_sum (fun (i : {i : Fin 7 // i ∉ S}) (b : Bool) => if b then pr i.1 else 1 - pr i.1)]
      apply Finset.prod_eq_one; intro i _; simp [Fintype.sum_bool]
    rw [hone, one_mul]
  -- Bound `headPoly q t7 * tailPoly q t7 ≤ 47 / 10000`!
  have hmul_47 : headPoly q t7 * tailPoly q t7 ≤ 47 / 10000 := by
    rw [hmul_eq]
    -- Helper: product of 4 pairwise-independent vertex marginals `≤ 1/256`!
    have hind4 (v0 v1 v2 v3 : Fin 7) (E0 E1 E2 E3 : Finset (Fin 7))
        (hdisj01 : Disjoint E0 E1) (hdisj02 : Disjoint E0 E2) (hdisj03 : Disjoint E0 E3)
        (hdisj12 : Disjoint E1 E2) (hdisj13 : Disjoint E1 E3) (hdisj23 : Disjoint E2 E3)
        (f0 f1 f2 f3 : (Fin 7 → Bool) → ℝ)
        (hr0 : ∀ b b', (∀ j ∈ E0, b j = b' j) → f0 b = f0 b')
        (hr1 : ∀ b b', (∀ j ∈ E1, b j = b' j) → f1 b = f1 b')
        (hr2 : ∀ b b', (∀ j ∈ E2, b j = b' j) → f2 b = f2 b')
        (hr3 : ∀ b b', (∀ j ∈ E3, b j = b' j) → f3 b = f3 b')
        (hbd0 : ∀ b, 0 ≤ f0 b ∧ f0 b ≤ 1) (hbd1 : ∀ b, 0 ≤ f1 b ∧ f1 b ≤ 1)
        (hbd2 : ∀ b, 0 ≤ f2 b ∧ f2 b ≤ 1) (hbd3 : ∀ b, 0 ≤ f3 b ∧ f3 b ≤ 1)
        (hH : ∀ b, (∏ i : Fin 7, if g i (b (i + 6)) (b i) then (1 : ℝ) else 0) ≤ f0 b * f1 b * f2 b * f3 b)
        (hT : ∀ b, (∏ i : Fin 7, if g i (b (i + 6)) (b i) then (0 : ℝ) else 1) ≤ (1 - f0 b) * (1 - f1 b) * (1 - f2 b) * (1 - f3 b)) :
        (∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) * ∏ i : Fin 7, if g i (b (i + 6)) (b i) then (1 : ℝ) else 0) *
        (∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) * ∏ i : Fin 7, if g i (b (i + 6)) (b i) then (0 : ℝ) else 1) ≤ 47 / 10000 := by
      have hfac (u0 u1 u2 u3 : (Fin 7 → Bool) → ℝ)
          (hu0 : ∀ b b', (∀ j ∈ E0, b j = b' j) → u0 b = u0 b')
          (hu1 : ∀ b b', (∀ j ∈ E1, b j = b' j) → u1 b = u1 b')
          (hu2 : ∀ b b', (∀ j ∈ E2, b j = b' j) → u2 b = u2 b')
          (hu3 : ∀ b b', (∀ j ∈ E3, b j = b' j) → u3 b = u3 b') :
          ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) * (u0 b * u1 b * u2 b * u3 b) =
          (∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) * u0 b) *
          (∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) * u1 b) *
          (∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) * u2 b) *
          (∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) * u3 b) := by
        have hpair (A B : Finset (Fin 7)) (hAB : Disjoint A B) (fA fB : (Fin 7 → Bool) → ℝ)
            (hA : ∀ b b', (∀ j ∈ A, b j = b' j) → fA b = fA b')
            (hB : ∀ b b', (∀ j ∈ B, b j = b' j) → fB b = fB b') :
            ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) * (fA b * fB b) =
            (∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) * fA b) *
            (∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) * fB b) := by
          let U := A ∪ B
          have h1 := hsum_pair_gen U (fun a => fA (fun i => if h : i ∈ U then a ⟨i, h⟩ else false) * fB (fun i => if h : i ∈ U then a ⟨i, h⟩ else false))
          have h2 := hsum_pair_gen A (fun a => fA (fun i => if h : i ∈ A then a ⟨i, h⟩ else false))
          have h3 := hsum_pair_gen B (fun a => fB (fun i => if h : i ∈ B then a ⟨i, h⟩ else false))
          have heq1 : ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) * (fA b * fB b) =
              ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) *
                (fA (fun i => if h : i ∈ U then (fun j : U => b j.1) ⟨i, h⟩ else false) *
                 fB (fun i => if h : i ∈ U then (fun j : U => b j.1) ⟨i, h⟩ else false)) :=
            Finset.sum_congr rfl fun b _ => by
              congr 1; congr 1
              · exact hA _ _ fun j hj => by simp [U, hj]
              · exact hB _ _ fun j hj => by simp [U, hj]
          have heq2 : ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) * fA b =
              ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) *
                fA (fun i => if h : i ∈ A then (fun j : A => b j.1) ⟨i, h⟩ else false) :=
            Finset.sum_congr rfl fun b _ => by congr 1; exact hA _ _ fun j hj => by simp [hj]
          have heq3 : ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) * fB b =
              ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) *
                fB (fun i => if h : i ∈ B then (fun j : B => b j.1) ⟨i, h⟩ else false) :=
            Finset.sum_congr rfl fun b _ => by congr 1; exact hB _ _ fun j hj => by simp [hj]
          rw [heq1, heq2, heq3, h1, h2, h3]
          let eAB : ((A → Bool) × (B → Bool)) ≃ (U → Bool) :=
            { toFun := fun ⟨x, y⟩ i => if h : i.1 ∈ A then x ⟨i.1, h⟩ else y ⟨i.1, (Finset.mem_union.mp i.2).resolve_left h⟩
              invFun := fun z => (fun i => z ⟨i.1, Finset.mem_union_left B i.2⟩, fun i => z ⟨i.1, Finset.mem_union_right A i.2⟩)
              left_inv := fun ⟨x, y⟩ => Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi])
                (funext fun ⟨i, hi⟩ => by simp [Finset.disjoint_right.mp hAB hi])
              right_inv := fun z => funext fun ⟨i, hi⟩ => by by_cases h : i ∈ A <;> simp [h] }
          rw [← Equiv.sum_comp eAB, Fintype.sum_prod_type, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro x _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
          have hm : (∏ i : U, if eAB (x, y) i then pr i.1 else 1 - pr i.1) =
              (∏ i : A, if x i then pr i.1 else 1 - pr i.1) * (∏ i : B, if y i then pr i.1 else 1 - pr i.1) := by
            let gv : Fin 7 → ℝ := fun i =>
              if h : i ∈ A then (if x ⟨i, h⟩ then pr i else 1 - pr i)
              else if h' : i ∈ B then (if y ⟨i, h'⟩ then pr i else 1 - pr i) else 1
            have hU : (∏ i : U, if eAB (x, y) i then pr i.1 else 1 - pr i.1) = ∏ i ∈ U, gv i := by
              rw [← Finset.prod_coe_sort U gv]
              apply Finset.prod_congr rfl; intro ⟨i, hi⟩ _
              by_cases hA' : i ∈ A
              · simp [eAB, gv, hA']
              · simp [eAB, gv, hA', (Finset.mem_union.mp hi).resolve_left hA']
            have hA' : (∏ i : A, if x i then pr i.1 else 1 - pr i.1) = ∏ i ∈ A, gv i := by
              rw [← Finset.prod_coe_sort A gv]
              apply Finset.prod_congr rfl; intro ⟨i, hi⟩ _; simp [gv, hi]
            have hB' : (∏ i : B, if y i then pr i.1 else 1 - pr i.1) = ∏ i ∈ B, gv i := by
              rw [← Finset.prod_coe_sort B gv]
              apply Finset.prod_congr rfl; intro ⟨i, hi⟩ _
              simp [gv, hi, Finset.disjoint_right.mp hAB hi]
            rw [hU, hA', hB', Finset.prod_union hAB]
          have hA_eq : fA (fun i => if h : i ∈ U then eAB (x, y) ⟨i, h⟩ else false) =
              fA (fun i => if h : i ∈ A then x ⟨i, h⟩ else false) := hA _ _ fun j hj => by simp [eAB, U, hj]
          have hB_eq : fB (fun i => if h : i ∈ U then eAB (x, y) ⟨i, h⟩ else false) =
              fB (fun i => if h : i ∈ B then y ⟨i, h⟩ else false) := hB _ _ fun j hj => by
            simp [eAB, U, hj, Finset.disjoint_right.mp hAB hj]
          rw [hm, hA_eq, hB_eq]; ring
        have s1 := hpair (E0 ∪ E1 ∪ E2) E3 (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj03, hdisj13⟩, hdisj23⟩)
          (fun b => u0 b * u1 b * u2 b) u3
          (fun b b' h => by rw [hu0 b b' fun j hj => h j (by simp [hj]), hu1 b b' fun j hj => h j (by simp [hj]), hu2 b b' fun j hj => h j (by simp [hj])]) hu3
        have s2 := hpair (E0 ∪ E1) E2 (Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩)
          (fun b => u0 b * u1 b) u2
          (fun b b' h => by rw [hu0 b b' fun j hj => h j (by simp [hj]), hu1 b b' fun j hj => h j (by simp [hj])]) hu2
        have s3 := hpair E0 E1 hdisj01 u0 u1 hu0 hu1
        rw [s1, s2, s3]
      have h1 := Finset.sum_le_sum (s := Finset.univ) fun b _ => mul_le_mul_of_nonneg_left (hH b) (hmu7_nn b)
      have h2 := Finset.sum_le_sum (s := Finset.univ) fun b _ => mul_le_mul_of_nonneg_left (hT b) (hmu7_nn b)
      rw [hfac f0 f1 f2 f3 hr0 hr1 hr2 hr3] at h1
      rw [hfac (fun b => 1 - f0 b) (fun b => 1 - f1 b) (fun b => 1 - f2 b) (fun b => 1 - f3 b)
        (fun b b' h => by rw [hr0 b b' h]) (fun b b' h => by rw [hr1 b b' h])
        (fun b b' h => by rw [hr2 b b' h]) (fun b b' h => by rw [hr3 b b' h])] at h2
      have hcompl (f : (Fin 7 → Bool) → ℝ) :
          ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) * (1 - f b) =
          1 - ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) * f b := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
        have : ∑ b : Fin 7 → Bool, ∏ i : Fin 7, (if b i then pr i else 1 - pr i) = 1 := by
          rw [← Fintype.prod_sum (fun (i : Fin 7) (b : Bool) => if b then pr i else 1 - pr i)]
          apply Finset.prod_eq_one; intro i _; simp [Fintype.sum_bool]
        rw [this]
      rw [hcompl f0, hcompl f1, hcompl f2, hcompl f3] at h2
      set m0 := ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) * f0 b
      set m1 := ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) * f1 b
      set m2 := ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) * f2 b
      set m3 := ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) * f3 b
      have hnn (f : (Fin 7 → Bool) → ℝ) (hf : ∀ b, 0 ≤ f b ∧ f b ≤ 1) :
          0 ≤ ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) * f b :=
        Finset.sum_nonneg fun b _ => mul_nonneg (hmu7_nn b) (hf b).1
      have hle1 (f : (Fin 7 → Bool) → ℝ) (hf : ∀ b, 0 ≤ f b ∧ f b ≤ 1) :
          0 ≤ 1 - ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) * f b := by
        rw [← hcompl]; exact Finset.sum_nonneg fun b _ => mul_nonneg (hmu7_nn b) (sub_nonneg.mpr (hf b).2)
      have hH_nn : 0 ≤ ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) * ∏ i : Fin 7, if g i (b (i + 6)) (b i) then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun b _ => mul_nonneg (hmu7_nn b) (Finset.prod_nonneg fun i _ => by split_ifs <;> norm_num)
      have hT_nn : 0 ≤ ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) * ∏ i : Fin 7, if g i (b (i + 6)) (b i) then (0 : ℝ) else 1 :=
        Finset.sum_nonneg fun b _ => mul_nonneg (hmu7_nn b) (Finset.prod_nonneg fun i _ => by split_ifs <;> norm_num)
      have hprod := mul_le_mul h1 h2 hT_nn (mul_nonneg (mul_nonneg (mul_nonneg (hnn f0 hbd0) (hnn f1 hbd1)) (hnn f2 hbd2)) (hnn f3 hbd3))
      have heq : (m0 * m1 * m2 * m3) * ((1 - m0) * (1 - m1) * (1 - m2) * (1 - m3)) =
          (m0 * (1 - m0)) * (m1 * (1 - m1)) * (m2 * (1 - m2)) * (m3 * (1 - m3)) := by ring
      have p0 := mul_le_mul (pq_le_quarter (x := m0)) (pq_le_quarter (x := m1)) (mul_nonneg (hnn f1 hbd1) (hle1 f1 hbd1)) (by norm_num)
      have p1 := mul_le_mul p0 (pq_le_quarter (x := m2)) (mul_nonneg (hnn f2 hbd2) (hle1 f2 hbd2)) (by norm_num)
      have p2 := mul_le_mul p1 (pq_le_quarter (x := m3)) (mul_nonneg (hnn f3 hbd3) (hle1 f3 hbd3)) (by norm_num)
      linarith only [hprod, heq, p2]
    -- Case 1: some vertex `k` ignores one of its two cycle edges → `hind4` directly gives `≤ 1/256`!
    by_cases hdeg : ∃ k : Fin 7, (∀ y, g k false y = g k true y) ∨ (∀ x, g k x false = g k x true)
    · obtain ⟨k, hk⟩ := hdeg
      have hgi (i : Fin 7) (b : Fin 7 → Bool) :
          (∏ j : Fin 7, if g j (b (j + 6)) (b j) then (1 : ℝ) else 0) ≤ if g i (b (i + 6)) (b i) then 1 else 0 := by
        by_cases h : g i (b (i + 6)) (b i) = true
        · rw [if_pos h]; exact Finset.prod_le_one (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num)
        · rw [if_neg h]; exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h])).le
      have hgt (i : Fin 7) (b : Fin 7 → Bool) :
          (∏ j : Fin 7, if g j (b (j + 6)) (b j) then (0 : ℝ) else 1) ≤ 1 - (if g i (b (i + 6)) (b i) then 1 else 0) := by
        by_cases h : g i (b (i + 6)) (b i) = true
        · rw [if_pos h, sub_self]; exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h])).le
        · rw [if_neg h, sub_zero]; exact Finset.prod_le_one (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num)
      have h4 (i0 i1 i2 i3 : Fin 7) (E0 E1 E2 E3 : Finset (Fin 7))
          (hd01 : Disjoint E0 E1) (hd02 : Disjoint E0 E2) (hd03 : Disjoint E0 E3)
          (hd12 : Disjoint E1 E2) (hd13 : Disjoint E1 E3) (hd23 : Disjoint E2 E3)
          (hm0 : ∀ (b b' : Fin 7 → Bool), (∀ j ∈ E0, b j = b' j) → g i0 (b (i0 + 6)) (b i0) = g i0 (b' (i0 + 6)) (b' i0))
          (hm1 : ∀ (b b' : Fin 7 → Bool), (∀ j ∈ E1, b j = b' j) → g i1 (b (i1 + 6)) (b i1) = g i1 (b' (i1 + 6)) (b' i1))
          (hm2 : ∀ (b b' : Fin 7 → Bool), (∀ j ∈ E2, b j = b' j) → g i2 (b (i2 + 6)) (b i2) = g i2 (b' (i2 + 6)) (b' i2))
          (hm3 : ∀ (b b' : Fin 7 → Bool), (∀ j ∈ E3, b j = b' j) → g i3 (b (i3 + 6)) (b i3) = g i3 (b' (i3 + 6)) (b' i3)) :=
        hind4 i0 i1 i2 i3 E0 E1 E2 E3 hd01 hd02 hd03 hd12 hd13 hd23
          (fun b => if g i0 (b (i0 + 6)) (b i0) then 1 else 0)
          (fun b => if g i1 (b (i1 + 6)) (b i1) then 1 else 0)
          (fun b => if g i2 (b (i2 + 6)) (b i2) then 1 else 0)
          (fun b => if g i3 (b (i3 + 6)) (b i3) then 1 else 0)
          (fun b b' h => by simp [hm0 b b' h]) (fun b b' h => by simp [hm1 b b' h])
          (fun b b' h => by simp [hm2 b b' h]) (fun b b' h => by simp [hm3 b b' h])
          (fun _ => by split_ifs <;> norm_num) (fun _ => by split_ifs <;> norm_num)
          (fun _ => by split_ifs <;> norm_num) (fun _ => by split_ifs <;> norm_num)
          (fun b => by
            by_cases h : ∀ r ∈ ({i0, i1, i2, i3} : Finset (Fin 7)), g r (b (r + 6)) (b r) = true
            · simp [h i0 (by simp), h i1 (by simp), h i2 (by simp), h i3 (by simp)]
              exact Finset.prod_le_one (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num)
            · push Not at h; obtain ⟨r, hr, hrf⟩ := h
              have h0 : ∏ j : Fin 7, (if g j (b (j + 6)) (b j) then (1 : ℝ) else 0) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hrf])
              rw [h0]; positivity)
          (fun b => by
            by_cases h : ∀ r ∈ ({i0, i1, i2, i3} : Finset (Fin 7)), g r (b (r + 6)) (b r) = false
            · simp [h i0 (by simp), h i1 (by simp), h i2 (by simp), h i3 (by simp)]
              exact Finset.prod_le_one (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num)
            · push Not at h; obtain ⟨r, hr, hrt⟩ := h
              have hrt' : g r (b (r + 6)) (b r) = true := Bool.eq_true_of_not_eq_false hrt
              have h0 : ∏ j : Fin 7, (if g j (b (j + 6)) (b j) then (0 : ℝ) else 1) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hrt'])
              rw [h0]; have hnn : ∀ x : Bool, 0 ≤ 1 - (if x then (1 : ℝ) else 0) := fun x => by cases x <;> norm_num
              exact mul_nonneg (mul_nonneg (mul_nonneg (hnn _) (hnn _)) (hnn _)) (hnn _))
      rcases hk with hign | hign
      · exact h4 k (k + 2) (k + 4) (k + 6) {k} {k + 1, k + 2} {k + 3, k + 4} {k + 5, k + 6}
          (by fin_cases k <;> decide) (by fin_cases k <;> decide) (by fin_cases k <;> decide)
          (by fin_cases k <;> decide) (by fin_cases k <;> decide) (by fin_cases k <;> decide)
          (fun b b' h => by rw [← h k (by simp)]; cases b (k + 6) <;> cases b' (k + 6) <;> simp [hign])
          (fun b b' h => by rw [h (k + 2) (by simp), h (k + 2 + 6) (by simp [show k + 2 + 6 = k + 1 by fin_cases k <;> decide])])
          (fun b b' h => by rw [h (k + 4) (by simp), h (k + 4 + 6) (by simp [show k + 4 + 6 = k + 3 by fin_cases k <;> decide])])
          (fun b b' h => by rw [h (k + 6) (by simp), h (k + 6 + 6) (by simp [show k + 6 + 6 = k + 5 by fin_cases k <;> decide])])
      · exact h4 k (k + 1) (k + 3) (k + 5) {k + 6} {k, k + 1} {k + 2, k + 3} {k + 4, k + 5}
          (by fin_cases k <;> decide) (by fin_cases k <;> decide) (by fin_cases k <;> decide)
          (by fin_cases k <;> decide) (by fin_cases k <;> decide) (by fin_cases k <;> decide)
          (fun b b' h => by rw [← h (k + 6) (by simp)]; cases b k <;> cases b' k <;> simp [hign])
          (fun b b' h => by rw [h (k + 1) (by simp), h (k + 1 + 6) (by simp [show k + 1 + 6 = k by fin_cases k <;> decide])])
          (fun b b' h => by rw [h (k + 3) (by simp), h (k + 3 + 6) (by simp [show k + 3 + 6 = k + 2 by fin_cases k <;> decide])])
          (fun b b' h => by rw [h (k + 5) (by simp), h (k + 5 + 6) (by simp [show k + 5 + 6 = k + 4 by fin_cases k <;> decide])])
    -- Case 2: every vertex is non-degenerate monotone → `AND` (`false`) or `OR` (`true`)!
    push Not at hdeg
    have ho_ex (i : Fin 7) : ∃ o : Bool, ∀ x y, g i x y = if o then x || y else x && y := by
      rcases mon2_eq_and_or (g i) (hg_mono i) (by obtain ⟨y, hy⟩ := (hdeg i).1; exact ⟨y, hy⟩)
        (by obtain ⟨x, hx⟩ := (hdeg i).2; exact ⟨x, hx⟩) with hA | hO
      · exact ⟨false, fun x y => by simp [hA]⟩
      · exact ⟨true, fun x y => by simp [hO]⟩
    choose o ho using ho_ex
    simp_rw [ho]
    -- Helper: run `c7_aaaaa_bound` on shifted/dualized `pr` when all `o` equal `false` or all `true`!
    by_cases hallF : ∀ i, o i = false
    · simp only [hallF, Bool.false_eq_true, ↓reduceIte]
      have hH_eq : ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) *
          ∏ i : Fin 7, (if b (i + 6) && b i then (1 : ℝ) else 0) = ∏ i : Fin 7, pr i := by
        rw [Finset.sum_eq_single (fun _ => true)]
        · simp
        · intro b _ hne
          have ⟨i, hi⟩ : ∃ i, b i = false := by
            by_contra! hall; exact hne (funext fun i => Bool.eq_true_of_not_eq_false (hall i))
          have h0 : ∏ j : Fin 7, (if b (j + 6) && b j then (1 : ℝ) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
          rw [h0, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hT_eq : ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) *
          ∏ i : Fin 7, (if b (i + 6) && b i then (0 : ℝ) else 1) =
          ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) *
            (if (∏ i : Fin 7, if b i && b (i + 1) then (0 : ℝ) else 1) = 1 then 1 else 0) := by
        apply Finset.sum_congr rfl; intro b _; congr 1
        have hp_eq : (∏ i : Fin 7, if b (i + 6) && b i then (0 : ℝ) else 1) =
            ∏ i : Fin 7, if b i && b (i + 1) then (0 : ℝ) else 1 := by
          let eR : Fin 7 ≃ Fin 7 :=
            { toFun := fun i => i + 1, invFun := fun i => i - 1,
              left_inv := fun i => by simp, right_inv := fun i => by simp }
          rw [← Equiv.prod_comp eR]
          apply Finset.prod_congr rfl; intro i _
          have hb_eq : b (i + 1 + 6) = b i :=
            congrArg b (by rw [add_assoc, show (1 : Fin 7) + 6 = 0 from rfl, add_zero])
          simp only [eR, Equiv.coe_fn_mk, hb_eq, Bool.and_comm]
        rw [hp_eq]
        by_cases h1 : ∀ i : Fin 7, (b i && b (i + 1)) = false
        · rw [show (∏ i : Fin 7, if b i && b (i + 1) then (0 : ℝ) else 1) = 1 from
            Finset.prod_eq_one fun i _ => by rw [h1 i]; simp]; simp
        · push Not at h1; obtain ⟨i, hi⟩ := h1
          have ht : (b i && b (i + 1)) = true := Bool.eq_true_of_not_eq_false hi
          have h0 : ∏ j : Fin 7, (if b j && b (j + 1) then (0 : ℝ) else 1) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ht])
          rw [h0]; norm_num
      rw [hH_eq, hT_eq]; exact c7_aaaaa_bound pr hpr
    by_cases hallT : ∀ i, o i = true
    · simp only [hallT, ↓reduceIte]
      -- Flip all 7 bits: reduces to `c7_aaaaa_bound (fun i => 1 - pr i)`!
      let fl : (Fin 7 → Bool) ≃ (Fin 7 → Bool) :=
        { toFun := fun b i => !b i, invFun := fun b i => !b i,
          left_inv := fun b => funext fun i => Bool.not_not _, right_inv := fun b => funext fun i => Bool.not_not _ }
      have hflip (f : (Fin 7 → Bool) → ℝ) :
          ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) * f b =
          ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then 1 - pr i else 1 - (1 - pr i)) * f (fl b) := by
        rw [← Equiv.sum_comp fl]; apply Finset.sum_congr rfl; intro b _
        congr 1; apply Finset.prod_congr rfl; intro i _; cases hbi : b i <;> simp [fl, hbi]
      rw [hflip, hflip, mul_comm]
      have hH_eq : ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then 1 - pr i else 1 - (1 - pr i)) *
          ∏ i : Fin 7, (if !b (i + 6) || !b i then (0 : ℝ) else 1) = ∏ i : Fin 7, (1 - pr i) := by
        rw [Finset.sum_eq_single (fun _ => true)]
        · simp
        · intro b _ hne
          have ⟨i, hi⟩ : ∃ i, b i = false := by
            by_contra! hall; exact hne (funext fun i => Bool.eq_true_of_not_eq_false (hall i))
          have h0 : ∏ j : Fin 7, (if !b (j + 6) || !b j then (0 : ℝ) else 1) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
          rw [h0, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hT_eq : ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then 1 - pr i else 1 - (1 - pr i)) *
          ∏ i : Fin 7, (if !b (i + 6) || !b i then (1 : ℝ) else 0) =
          ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then 1 - pr i else 1 - (1 - pr i)) *
            (if (∏ i : Fin 7, if b i && b (i + 1) then (0 : ℝ) else 1) = 1 then 1 else 0) := by
        apply Finset.sum_congr rfl; intro b _; congr 1
        have hp_eq : (∏ i : Fin 7, if !b (i + 6) || !b i then (1 : ℝ) else 0) =
            ∏ i : Fin 7, if b i && b (i + 1) then (0 : ℝ) else 1 := by
          let eR : Fin 7 ≃ Fin 7 :=
            { toFun := fun i => i + 1, invFun := fun i => i - 1,
              left_inv := fun i => by simp, right_inv := fun i => by simp }
          rw [← Equiv.prod_comp eR]
          apply Finset.prod_congr rfl; intro i _
          have hb_eq : b (i + 1 + 6) = b i :=
            congrArg b (by rw [add_assoc, show (1 : Fin 7) + 6 = 0 from rfl, add_zero])
          simp only [eR, Equiv.coe_fn_mk, hb_eq]; cases b i <;> cases b (i + 1) <;> norm_num
        rw [hp_eq]
        by_cases h1 : ∀ i : Fin 7, (b i && b (i + 1)) = false
        · rw [show (∏ i : Fin 7, if b i && b (i + 1) then (0 : ℝ) else 1) = 1 from
            Finset.prod_eq_one fun i _ => by rw [h1 i]; simp]; simp
        · push Not at h1; obtain ⟨i, hi⟩ := h1
          have ht : (b i && b (i + 1)) = true := Bool.eq_true_of_not_eq_false hi
          have h0 : ∏ j : Fin 7, (if b j && b (j + 1) then (0 : ℝ) else 1) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ht])
          rw [h0]; norm_num
      rw [show (∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then 1 - pr i else 1 - (1 - pr i)) *
            ∏ i : Fin 7, if (fl b) (i + 6) || (fl b) i then (0 : ℝ) else 1) = ∏ i : Fin 7, (1 - pr i) from hH_eq,
          show (∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then 1 - pr i else 1 - (1 - pr i)) *
            ∏ i : Fin 7, if (fl b) (i + 6) || (fl b) i then (1 : ℝ) else 0) = _ from hT_eq]
      exact c7_aaaaa_bound (fun i => 1 - pr i) (fun i => ⟨sub_nonneg.mpr (hpr i).2, sub_le_self _ (hpr i).1⟩)
    -- Case 3: mixed `o` (at least one `false` and at least one `true`) → always `≤ 1/256 < 47/10000`!
    -- Every edge `i` where `o i ≠ o (i + 1)` is forced (`true` in `H`, `false` in `T`).
    let forced : Finset (Fin 7) := Finset.univ.filter fun i => o i ≠ o (i + 1)
    have hforced_H (i : Fin 7) (hi : i ∈ forced) (b : Fin 7 → Bool)
        (hprod : ∏ j : Fin 7, (if (if o j then b (j + 6) || b j else b (j + 6) && b j) then (1 : ℝ) else 0) = 1) :
        b i = true := by
      have hall (j : Fin 7) : (if o j then b (j + 6) || b j else b (j + 6) && b j) = true := by
        by_contra hc; have hf : (if o j then b (j + 6) || b j else b (j + 6) && b j) = false := Bool.eq_false_iff.mpr hc
        have h0 : ∏ r : Fin 7, (if (if o r then b (r + 6) || b r else b (r + 6) && b r) then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hf])
        linarith
      have hne := (Finset.mem_filter.mp hi).2
      cases hoi : o i <;> cases hoi1 : o (i + 1)
      · exact (hne (hoi.trans hoi1.symm)).elim
      · have := hall i; simp [hoi] at this; exact this.2
      · have := hall (i + 1); simp [hoi1, show i + 1 + 6 = i by fin_cases i <;> decide] at this; exact this.1
      · exact (hne (hoi.trans hoi1.symm)).elim
    have hforced_T (i : Fin 7) (hi : i ∈ forced) (b : Fin 7 → Bool)
        (hprod : ∏ j : Fin 7, (if (if o j then b (j + 6) || b j else b (j + 6) && b j) then (0 : ℝ) else 1) = 1) :
        b i = false := by
      have hall (j : Fin 7) : (if o j then b (j + 6) || b j else b (j + 6) && b j) = false := by
        by_contra hc; have ht : (if o j then b (j + 6) || b j else b (j + 6) && b j) = true := Bool.eq_true_of_not_eq_false hc
        have h0 : ∏ r : Fin 7, (if (if o r then b (r + 6) || b r else b (r + 6) && b r) then (0 : ℝ) else 1) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [ht])
        linarith
      have hne := (Finset.mem_filter.mp hi).2
      cases hoi : o i <;> cases hoi1 : o (i + 1)
      · exact (hne (hoi.trans hoi1.symm)).elim
      · have := hall (i + 1); simp [hoi1, show i + 1 + 6 = i by fin_cases i <;> decide] at this; exact this.1
      · have := hall i; simp [hoi] at this; exact this.2
      · exact (hne (hoi.trans hoi1.symm)).elim
    by_cases hf4 : 4 ≤ forced.card
    · have hH_le : ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) *
          ∏ j : Fin 7, (if (if o j then b (j + 6) || b j else b (j + 6) && b j) then (1 : ℝ) else 0) ≤
          ∏ i ∈ forced, pr i := by
        have h1 := Finset.sum_le_sum (s := Finset.univ) fun b _ => mul_le_mul_of_nonneg_left (show
          (∏ j : Fin 7, if (if o j then b (j + 6) || b j else b (j + 6) && b j) then (1 : ℝ) else 0) ≤
          ∏ i : forced, (if b i.1 then (1 : ℝ) else 0) by
            by_cases hall : ∀ j : Fin 7, (if o j then b (j + 6) || b j else b (j + 6) && b j) = true
            · have hp1 : ∏ j : Fin 7, (if (if o j then b (j + 6) || b j else b (j + 6) && b j) then (1 : ℝ) else 0) = 1 :=
                Finset.prod_eq_one fun j _ => by simp [hall j]
              rw [hp1, Finset.prod_eq_one fun i _ => by simp [hforced_H i.1 i.2 b hp1]]
            · push Not at hall; obtain ⟨j, hj⟩ := hall
              rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])]
              exact Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num) (hmu7_nn b)
        rw [hsum_pair_gen forced (fun a => ∏ i : forced, if a i then (1 : ℝ) else 0)] at h1
        have heq : ∑ a : forced → Bool, (∏ i : forced, if a i then pr i.1 else 1 - pr i.1) *
            ∏ i : forced, (if a i then (1 : ℝ) else 0) = ∏ i ∈ forced, pr i := by
          rw [← Finset.prod_coe_sort forced]
          have : ∀ a : forced → Bool,
              (∏ i : forced, if a i then pr i.1 else 1 - pr i.1) * ∏ i : forced, (if a i then (1 : ℝ) else 0) =
              ∏ i : forced, (if a i then pr i.1 else 0) := fun a => by
            rw [← Finset.prod_mul_distrib]; apply Finset.prod_congr rfl; intro i _; cases a i <;> simp
          simp_rw [this]
          rw [← Fintype.prod_sum (fun (i : forced) (x : Bool) => if x then pr i.1 else 0)]
          apply Finset.prod_congr rfl; intro i _; simp [Fintype.sum_bool]
        linarith only [h1, heq]
      have hT_le : ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) *
          ∏ j : Fin 7, (if (if o j then b (j + 6) || b j else b (j + 6) && b j) then (0 : ℝ) else 1) ≤
          ∏ i ∈ forced, (1 - pr i) := by
        have h1 := Finset.sum_le_sum (s := Finset.univ) fun b _ => mul_le_mul_of_nonneg_left (show
          (∏ j : Fin 7, if (if o j then b (j + 6) || b j else b (j + 6) && b j) then (0 : ℝ) else 1) ≤
          ∏ i : forced, (if b i.1 then (0 : ℝ) else 1) by
            by_cases hall : ∀ j : Fin 7, (if o j then b (j + 6) || b j else b (j + 6) && b j) = false
            · have hp1 : ∏ j : Fin 7, (if (if o j then b (j + 6) || b j else b (j + 6) && b j) then (0 : ℝ) else 1) = 1 :=
                Finset.prod_eq_one fun j _ => by simp [hall j]
              rw [hp1, Finset.prod_eq_one fun i _ => by simp [hforced_T i.1 i.2 b hp1]]
            · push Not at hall; obtain ⟨j, hj⟩ := hall
              have hjt : _ = true := Bool.eq_true_of_not_eq_false hj
              rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hjt])]
              exact Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num) (hmu7_nn b)
        rw [hsum_pair_gen forced (fun a => ∏ i : forced, if a i then (0 : ℝ) else 1)] at h1
        have heq : ∑ a : forced → Bool, (∏ i : forced, if a i then pr i.1 else 1 - pr i.1) *
            ∏ i : forced, (if a i then (0 : ℝ) else 1) = ∏ i ∈ forced, (1 - pr i) := by
          rw [← Finset.prod_coe_sort forced]
          have : ∀ a : forced → Bool,
              (∏ i : forced, if a i then pr i.1 else 1 - pr i.1) * ∏ i : forced, (if a i then (0 : ℝ) else 1) =
              ∏ i : forced, (if a i then 0 else 1 - pr i.1) := fun a => by
            rw [← Finset.prod_mul_distrib]; apply Finset.prod_congr rfl; intro i _; cases a i <;> simp
          simp_rw [this]
          rw [← Fintype.prod_sum (fun (i : forced) (x : Bool) => if x then 0 else 1 - pr i.1)]
          apply Finset.prod_congr rfl; intro i _; simp [Fintype.sum_bool]
        linarith only [h1, heq]
      have hH_nn : 0 ≤ ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) *
          ∏ j : Fin 7, (if (if o j then b (j + 6) || b j else b (j + 6) && b j) then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun b _ => mul_nonneg (hmu7_nn b) (Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num)
      have hT_nn : 0 ≤ ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) *
          ∏ j : Fin 7, (if (if o j then b (j + 6) || b j else b (j + 6) && b j) then (0 : ℝ) else 1) :=
        Finset.sum_nonneg fun b _ => mul_nonneg (hmu7_nn b) (Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num)
      have hm := mul_le_mul hH_le hT_le hT_nn (Finset.prod_nonneg fun i _ => (hpr i).1)
      rw [← Finset.prod_mul_distrib] at hm
      have hpb : ∏ i ∈ forced, (pr i * (1 - pr i)) ≤ (1 / 4 : ℝ) ^ forced.card := by
        calc ∏ i ∈ forced, (pr i * (1 - pr i)) ≤ ∏ _i ∈ forced, (1 / 4 : ℝ) :=
              Finset.prod_le_prod (fun i _ => mul_nonneg (hpr i).1 (sub_nonneg.mpr (hpr i).2)) (fun i _ => pq_le_quarter)
          _ = (1 / 4 : ℝ) ^ forced.card := by simp
      have hp4 : (1 / 4 : ℝ) ^ forced.card ≤ (1 / 4 : ℝ) ^ 4 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hf4
      linarith only [hm, hpb, hp4]
    · -- `< 4` transitions on `C₇` means exactly 2 transitions: one block of `a ∈ {1..6}` `false`s and `7 - a` `true`s!
      push Not at hf4
      -- Direct 128-case finite check? Even cleaner: pick the start `s` of the `false`-block (`o (s+6) = true ∧ o s = false`)!
      -- There exists `s` with `o (s + 6) = true ∧ o s = false` since not all `false` and not all `true`!
      have hex_start : ∃ s : Fin 7, o (s + 6) = true ∧ o s = false := by
        push Not at hallF hallT
        obtain ⟨a, ha⟩ := hallT
        have haF : o a = false := Bool.eq_false_iff.mpr ha
        by_contra! hall
        have hstep (k : ℕ) : o (Nat.iterate (· + 6) k a) = false := by
          induction k with
          | zero => exact haF
          | succ k ih =>
            rw [Function.iterate_succ_apply']
            cases hc : o (Nat.iterate (· + 6) k a + 6)
            · rfl
            · exact (hall (Nat.iterate (· + 6) k a) hc ih).elim
        obtain ⟨t, ht⟩ := hallF
        have hval := hstep ((a - t).val)
        have hit : Nat.iterate (· + 6) ((a - t).val) a = t := by
          fin_cases a <;> fin_cases t <;> decide
        rw [hit] at hval; exact ht hval
      obtain ⟨s, hs_prev, hs_0⟩ := hex_start
      -- Split on the exact block `(o (s+1), o (s+2), o (s+3), o (s+4), o (s+5))`!
      -- Since `forced.card ≤ 3`, the block MUST be contiguous `F^a T^(7-a)` for `a ∈ {1..6}`!
      have hblock (a : ℕ) (ha1 : 1 ≤ a) (ha6 : a ≤ 6)
          (hF : ∀ k : Fin 7, k.val < a → o (s + k) = false)
          (hT : ∀ k : Fin 7, a ≤ k.val → o (s + k) = true) :
          (∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) *
            ∏ i : Fin 7, if (if o i then b (i + 6) || b i else b (i + 6) && b i) then (1 : ℝ) else 0) *
          (∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) *
            ∏ i : Fin 7, if (if o i then b (i + 6) || b i else b (i + 6) && b i) then (0 : ℝ) else 1) ≤ 47 / 10000 := by
        -- Disjoint-edge product bound `≤ (1/4)^4 = 1/256` for ALL 6 values `a ∈ {1,2,3,4,5,6}`!
        have h1 (fH0 fH1 fH2 fH3 fT0 fT1 fT2 fT3 : (Fin 7 → Bool) → ℝ)
            (E0 E1 E2 E3 : Finset (Fin 7))
            (hd01 : Disjoint E0 E1) (hd02 : Disjoint E0 E2) (hd03 : Disjoint E0 E3)
            (hd12 : Disjoint E1 E2) (hd13 : Disjoint E1 E3) (hd23 : Disjoint E2 E3)
            (h0 : ∀ b, fT0 b = 1 - fH0 b) (h1' : ∀ b, fT1 b = 1 - fH1 b)
            (h2 : ∀ b, fT2 b = 1 - fH2 b) (h3 : ∀ b, fT3 b = 1 - fH3 b)
            (hr0 : ∀ b b', (∀ j ∈ E0, b j = b' j) → fH0 b = fH0 b')
            (hr1 : ∀ b b', (∀ j ∈ E1, b j = b' j) → fH1 b = fH1 b')
            (hr2 : ∀ b b', (∀ j ∈ E2, b j = b' j) → fH2 b = fH2 b')
            (hr3 : ∀ b b', (∀ j ∈ E3, b j = b' j) → fH3 b = fH3 b')
            (hb0 : ∀ b, 0 ≤ fH0 b ∧ fH0 b ≤ 1) (hb1 : ∀ b, 0 ≤ fH1 b ∧ fH1 b ≤ 1)
            (hb2 : ∀ b, 0 ≤ fH2 b ∧ fH2 b ≤ 1) (hb3 : ∀ b, 0 ≤ fH3 b ∧ fH3 b ≤ 1)
            (hH : ∀ b, (∏ i : Fin 7, if (if o i then b (i + 6) || b i else b (i + 6) && b i) then (1 : ℝ) else 0) ≤
              fH0 b * fH1 b * fH2 b * fH3 b)
            (hT' : ∀ b, (∏ i : Fin 7, if (if o i then b (i + 6) || b i else b (i + 6) && b i) then (0 : ℝ) else 1) ≤
              fT0 b * fT1 b * fT2 b * fT3 b) :
            (∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) *
              ∏ i : Fin 7, if (if o i then b (i + 6) || b i else b (i + 6) && b i) then (1 : ℝ) else 0) *
            (∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) *
              ∏ i : Fin 7, if (if o i then b (i + 6) || b i else b (i + 6) && b i) then (0 : ℝ) else 1) ≤ 47 / 10000 := by
          simp_rw [← ho] at hH hT' ⊢
          simp_rw [h0, h1', h2, h3] at hT'
          exact hind4 0 0 0 0 E0 E1 E2 E3 hd01 hd02 hd03 hd12 hd13 hd23 fH0 fH1 fH2 fH3 hr0 hr1 hr2 hr3 hb0 hb1 hb2 hb3 hH hT'
        have hallH (b : Fin 7 → Bool) (hp1 : ∏ i : Fin 7, (if (if o i then b (i + 6) || b i else b (i + 6) && b i) then (1 : ℝ) else 0) = 1)
            (k : Fin 7) : (if o (s + k) then b (s + k + 6) || b (s + k) else b (s + k + 6) && b (s + k)) = true := by
          by_contra hc
          have hf : (if o (s + k) then b (s + k + 6) || b (s + k) else b (s + k + 6) && b (s + k)) = false := Bool.eq_false_iff.mpr hc
          have h0 : ∏ i : Fin 7, (if (if o i then b (i + 6) || b i else b (i + 6) && b i) then (1 : ℝ) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ (s + k)) (by simp [hf])
          linarith
        have hallT' (b : Fin 7 → Bool) (hp1 : ∏ i : Fin 7, (if (if o i then b (i + 6) || b i else b (i + 6) && b i) then (0 : ℝ) else 1) = 1)
            (k : Fin 7) : (if o (s + k) then b (s + k + 6) || b (s + k) else b (s + k + 6) && b (s + k)) = false := by
          by_contra hc
          have ht : (if o (s + k) then b (s + k + 6) || b (s + k) else b (s + k + 6) && b (s + k)) = true := Bool.eq_true_of_not_eq_false hc
          have h0 : ∏ i : Fin 7, (if (if o i then b (i + 6) || b i else b (i + 6) && b i) then (0 : ℝ) else 1) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ (s + k)) (by simp [ht])
          linarith
        have hmk_bit (b : Fin 7 → Bool) (u : Bool) : (if u then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by cases u <;> norm_num
        have hprodH_zero (b : Fin 7 → Bool)
            (h : ∏ i : Fin 7, (if (if o i then b (i + 6) || b i else b (i + 6) && b i) then (1 : ℝ) else 0) ≠ 1) :
            ∏ i : Fin 7, (if (if o i then b (i + 6) || b i else b (i + 6) && b i) then (1 : ℝ) else 0) = 0 := by
          by_contra hne; apply h; exact Finset.prod_eq_one fun i _ => by
            cases hc : (if o i then b (i + 6) || b i else b (i + 6) && b i)
            · exact (hne (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hc]))).elim
            · rfl
        have hprodT_zero (b : Fin 7 → Bool)
            (h : ∏ i : Fin 7, (if (if o i then b (i + 6) || b i else b (i + 6) && b i) then (0 : ℝ) else 1) ≠ 1) :
            ∏ i : Fin 7, (if (if o i then b (i + 6) || b i else b (i + 6) && b i) then (0 : ℝ) else 1) = 0 := by
          by_contra hne; apply h; exact Finset.prod_eq_one fun i _ => by
            cases hc : (if o i then b (i + 6) || b i else b (i + 6) && b i)
            · rfl
            · exact (hne (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hc]))).elim
        have hbit_nn (u : Bool) : 0 ≤ 1 - (if u then (1 : ℝ) else 0) := by cases u <;> norm_num
        -- Dispatch `a = 1, 2, 3, 4, 5, 6`!
        have hac : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by omega
        rcases hac with rfl | rfl | rfl | rfl | rfl | rfl
        · -- a=1: F T T T T T T -> factors: s+6, s, (s+1,s+2), (s+3,s+4)
          refine h1 (fun b => if b (s + 6) then 1 else 0) (fun b => if b s then 1 else 0)
            (fun b => if b (s + 1) || b (s + 2) then 1 else 0) (fun b => if b (s + 3) || b (s + 4) then 1 else 0)
            (fun b => 1 - if b (s + 6) then 1 else 0) (fun b => 1 - if b s then 1 else 0)
            (fun b => 1 - if b (s + 1) || b (s + 2) then 1 else 0) (fun b => 1 - if b (s + 3) || b (s + 4) then 1 else 0)
            {s + 6} {s} {s + 1, s + 2} {s + 3, s + 4}
            (by fin_cases s <;> decide) (by fin_cases s <;> decide) (by fin_cases s <;> decide)
            (by fin_cases s <;> decide) (by fin_cases s <;> decide) (by fin_cases s <;> decide)
            (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
            (fun b b' h => by simp [h (s + 6) (by simp)]) (fun b b' h => by simp [h s (by simp)])
            (fun b b' h => by simp [h (s + 1) (by simp), h (s + 2) (by simp)])
            (fun b b' h => by simp [h (s + 3) (by simp), h (s + 4) (by simp)])
            (fun b => hmk_bit b _) (fun b => hmk_bit b _) (fun b => hmk_bit b _) (fun b => hmk_bit b _)
            (fun b => by
              by_cases hp1 : ∏ i : Fin 7, (if (if o i then b (i + 6) || b i else b (i + 6) && b i) then (1 : ℝ) else 0) = 1
              · rw [hp1]
                have e0 := hallH b hp1 0; rw [hF 0 (by decide)] at e0; simp [add_zero] at e0
                have e2 := hallH b hp1 2; rw [hT 2 (by decide)] at e2; simp [show s + 2 + 6 = s + 1 by fin_cases s <;> decide] at e2
                have e4 := hallH b hp1 4; rw [hT 4 (by decide)] at e4; simp [show s + 4 + 6 = s + 3 by fin_cases s <;> decide] at e4
                simp [e0.1, e0.2, e2, e4]
              · rw [hprodH_zero b hp1]; positivity)
            (fun b => by
              by_cases hp1 : ∏ i : Fin 7, (if (if o i then b (i + 6) || b i else b (i + 6) && b i) then (0 : ℝ) else 1) = 1
              · rw [hp1]
                have e1 := hallT' b hp1 1; rw [hT 1 (by decide)] at e1; simp [show s + 1 + 6 = s by fin_cases s <;> decide] at e1
                have e2 := hallT' b hp1 2; rw [hT 2 (by decide)] at e2; simp [show s + 2 + 6 = s + 1 by fin_cases s <;> decide] at e2
                have e4 := hallT' b hp1 4; rw [hT 4 (by decide)] at e4; simp [show s + 4 + 6 = s + 3 by fin_cases s <;> decide] at e4
                have e6 := hallT' b hp1 6; rw [hT 6 (by decide)] at e6; simp at e6
                simp [e1.1, e2.1, e2.2, e4.1, e4.2, e6.2]
              · rw [hprodT_zero b hp1]
                exact mul_nonneg (mul_nonneg (mul_nonneg (hbit_nn _) (hbit_nn _)) (hbit_nn _)) (hbit_nn _))
        · -- a=2: F F T T T T T -> factors: s+6, s+1, (s+2,s+3), (s+4,s+5)
          refine h1 (fun b => if b (s + 6) then 1 else 0) (fun b => if b (s + 1) then 1 else 0)
            (fun b => if b (s + 2) || b (s + 3) then 1 else 0) (fun b => if b (s + 4) || b (s + 5) then 1 else 0)
            (fun b => 1 - if b (s + 6) then 1 else 0) (fun b => 1 - if b (s + 1) then 1 else 0)
            (fun b => 1 - if b (s + 2) || b (s + 3) then 1 else 0) (fun b => 1 - if b (s + 4) || b (s + 5) then 1 else 0)
            {s + 6} {s + 1} {s + 2, s + 3} {s + 4, s + 5}
            (by fin_cases s <;> decide) (by fin_cases s <;> decide) (by fin_cases s <;> decide)
            (by fin_cases s <;> decide) (by fin_cases s <;> decide) (by fin_cases s <;> decide)
            (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
            (fun b b' h => by simp [h (s + 6) (by simp)]) (fun b b' h => by simp [h (s + 1) (by simp)])
            (fun b b' h => by simp [h (s + 2) (by simp), h (s + 3) (by simp)])
            (fun b b' h => by simp [h (s + 4) (by simp), h (s + 5) (by simp)])
            (fun b => hmk_bit b _) (fun b => hmk_bit b _) (fun b => hmk_bit b _) (fun b => hmk_bit b _)
            (fun b => by
              by_cases hp1 : ∏ i : Fin 7, (if (if o i then b (i + 6) || b i else b (i + 6) && b i) then (1 : ℝ) else 0) = 1
              · rw [hp1]
                have e0 := hallH b hp1 0; rw [hF 0 (by decide)] at e0; simp [add_zero] at e0
                have e1 := hallH b hp1 1; rw [hF 1 (by decide)] at e1; simp at e1
                have e3 := hallH b hp1 3; rw [hT 3 (by decide)] at e3; simp [show s + 3 + 6 = s + 2 by fin_cases s <;> decide] at e3
                have e5 := hallH b hp1 5; rw [hT 5 (by decide)] at e5; simp [show s + 5 + 6 = s + 4 by fin_cases s <;> decide] at e5
                simp [e0.1, e1.2, e3, e5]
              · rw [hprodH_zero b hp1]; positivity)
            (fun b => by
              by_cases hp1 : ∏ i : Fin 7, (if (if o i then b (i + 6) || b i else b (i + 6) && b i) then (0 : ℝ) else 1) = 1
              · rw [hp1]
                have e2 := hallT' b hp1 2; rw [hT 2 (by decide)] at e2; simp [show s + 2 + 6 = s + 1 by fin_cases s <;> decide] at e2
                have e3 := hallT' b hp1 3; rw [hT 3 (by decide)] at e3; simp [show s + 3 + 6 = s + 2 by fin_cases s <;> decide] at e3
                have e5 := hallT' b hp1 5; rw [hT 5 (by decide)] at e5; simp [show s + 5 + 6 = s + 4 by fin_cases s <;> decide] at e5
                have e6 := hallT' b hp1 6; rw [hT 6 (by decide)] at e6; simp at e6
                simp [e2.1, e3.1, e3.2, e5.1, e5.2, e6.2]
              · rw [hprodT_zero b hp1]
                exact mul_nonneg (mul_nonneg (mul_nonneg (hbit_nn _) (hbit_nn _)) (hbit_nn _)) (hbit_nn _))
        · -- a=3: F F F T T T T -> factors: s+6, s+2, (s,s+1), (s+3,s+4)
          refine h1 (fun b => if b (s + 6) then 1 else 0) (fun b => if b (s + 2) then 1 else 0)
            (fun b => if b s && b (s + 1) then 1 else 0) (fun b => if b (s + 3) || b (s + 4) then 1 else 0)
            (fun b => 1 - if b (s + 6) then 1 else 0) (fun b => 1 - if b (s + 2) then 1 else 0)
            (fun b => 1 - if b s && b (s + 1) then 1 else 0) (fun b => 1 - if b (s + 3) || b (s + 4) then 1 else 0)
            {s + 6} {s + 2} {s, s + 1} {s + 3, s + 4}
            (by fin_cases s <;> decide) (by fin_cases s <;> decide) (by fin_cases s <;> decide)
            (by fin_cases s <;> decide) (by fin_cases s <;> decide) (by fin_cases s <;> decide)
            (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
            (fun b b' h => by simp [h (s + 6) (by simp)]) (fun b b' h => by simp [h (s + 2) (by simp)])
            (fun b b' h => by simp [h s (by simp), h (s + 1) (by simp)])
            (fun b b' h => by simp [h (s + 3) (by simp), h (s + 4) (by simp)])
            (fun b => hmk_bit b _) (fun b => hmk_bit b _) (fun b => hmk_bit b _) (fun b => hmk_bit b _)
            (fun b => by
              by_cases hp1 : ∏ i : Fin 7, (if (if o i then b (i + 6) || b i else b (i + 6) && b i) then (1 : ℝ) else 0) = 1
              · rw [hp1]
                have e0 := hallH b hp1 0; rw [hF 0 (by decide)] at e0; simp [add_zero] at e0
                have e1 := hallH b hp1 1; rw [hF 1 (by decide)] at e1; simp at e1
                have e2 := hallH b hp1 2; rw [hF 2 (by decide)] at e2; simp at e2
                have e4 := hallH b hp1 4; rw [hT 4 (by decide)] at e4; simp [show s + 4 + 6 = s + 3 by fin_cases s <;> decide] at e4
                simp [e0.1, e0.2, e1.2, e2.2, e4]
              · rw [hprodH_zero b hp1]; positivity)
            (fun b => by
              by_cases hp1 : ∏ i : Fin 7, (if (if o i then b (i + 6) || b i else b (i + 6) && b i) then (0 : ℝ) else 1) = 1
              · rw [hp1]
                have e1 := hallT' b hp1 1; rw [hF 1 (by decide)] at e1; simp [show s + 1 + 6 = s by fin_cases s <;> decide] at e1
                have e3 := hallT' b hp1 3; rw [hT 3 (by decide)] at e3; simp [show s + 3 + 6 = s + 2 by fin_cases s <;> decide] at e3
                have e4 := hallT' b hp1 4; rw [hT 4 (by decide)] at e4; simp [show s + 4 + 6 = s + 3 by fin_cases s <;> decide] at e4
                have e6 := hallT' b hp1 6; rw [hT 6 (by decide)] at e6; simp at e6
                cases h0 : b s <;> simp [h0, e1, e3.1, e4.1, e4.2, e6.2]
              · rw [hprodT_zero b hp1]
                exact mul_nonneg (mul_nonneg (mul_nonneg (hbit_nn _) (hbit_nn _)) (hbit_nn _)) (hbit_nn _))
        · -- a=4: F F F F T T T -> factors: s+6, s+3, (s,s+1), (s+2) -> wait (s+4,s+5)!
          refine h1 (fun b => if b (s + 6) then 1 else 0) (fun b => if b (s + 3) then 1 else 0)
            (fun b => if b s && b (s + 1) then 1 else 0) (fun b => if b (s + 4) || b (s + 5) then 1 else 0)
            (fun b => 1 - if b (s + 6) then 1 else 0) (fun b => 1 - if b (s + 3) then 1 else 0)
            (fun b => 1 - if b s && b (s + 1) then 1 else 0) (fun b => 1 - if b (s + 4) || b (s + 5) then 1 else 0)
            {s + 6} {s + 3} {s, s + 1} {s + 4, s + 5}
            (by fin_cases s <;> decide) (by fin_cases s <;> decide) (by fin_cases s <;> decide)
            (by fin_cases s <;> decide) (by fin_cases s <;> decide) (by fin_cases s <;> decide)
            (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
            (fun b b' h => by simp [h (s + 6) (by simp)]) (fun b b' h => by simp [h (s + 3) (by simp)])
            (fun b b' h => by simp [h s (by simp), h (s + 1) (by simp)])
            (fun b b' h => by simp [h (s + 4) (by simp), h (s + 5) (by simp)])
            (fun b => hmk_bit b _) (fun b => hmk_bit b _) (fun b => hmk_bit b _) (fun b => hmk_bit b _)
            (fun b => by
              by_cases hp1 : ∏ i : Fin 7, (if (if o i then b (i + 6) || b i else b (i + 6) && b i) then (1 : ℝ) else 0) = 1
              · rw [hp1]
                have e0 := hallH b hp1 0; rw [hF 0 (by decide)] at e0; simp [add_zero] at e0
                have e1 := hallH b hp1 1; rw [hF 1 (by decide)] at e1; simp at e1
                have e3 := hallH b hp1 3; rw [hF 3 (by decide)] at e3; simp at e3
                have e5 := hallH b hp1 5; rw [hT 5 (by decide)] at e5; simp [show s + 5 + 6 = s + 4 by fin_cases s <;> decide] at e5
                simp [e0.1, e0.2, e1.2, e3.2, e5]
              · rw [hprodH_zero b hp1]; positivity)
            (fun b => by
              by_cases hp1 : ∏ i : Fin 7, (if (if o i then b (i + 6) || b i else b (i + 6) && b i) then (0 : ℝ) else 1) = 1
              · rw [hp1]
                have e1 := hallT' b hp1 1; rw [hF 1 (by decide)] at e1; simp [show s + 1 + 6 = s by fin_cases s <;> decide] at e1
                have e4 := hallT' b hp1 4; rw [hT 4 (by decide)] at e4; simp [show s + 4 + 6 = s + 3 by fin_cases s <;> decide] at e4
                have e5 := hallT' b hp1 5; rw [hT 5 (by decide)] at e5; simp [show s + 5 + 6 = s + 4 by fin_cases s <;> decide] at e5
                have e6 := hallT' b hp1 6; rw [hT 6 (by decide)] at e6; simp at e6
                cases h0 : b s <;> simp [h0, e1, e4.1, e5.1, e5.2, e6.2]
              · rw [hprodT_zero b hp1]
                exact mul_nonneg (mul_nonneg (mul_nonneg (hbit_nn _) (hbit_nn _)) (hbit_nn _)) (hbit_nn _))
        · -- a=5: F F F F F T T -> factors: s+6, s+4, (s,s+1), (s+2,s+3)
          refine h1 (fun b => if b (s + 6) then 1 else 0) (fun b => if b (s + 4) then 1 else 0)
            (fun b => if b s && b (s + 1) then 1 else 0) (fun b => if b (s + 2) && b (s + 3) then 1 else 0)
            (fun b => 1 - if b (s + 6) then 1 else 0) (fun b => 1 - if b (s + 4) then 1 else 0)
            (fun b => 1 - if b s && b (s + 1) then 1 else 0) (fun b => 1 - if b (s + 2) && b (s + 3) then 1 else 0)
            {s + 6} {s + 4} {s, s + 1} {s + 2, s + 3}
            (by fin_cases s <;> decide) (by fin_cases s <;> decide) (by fin_cases s <;> decide)
            (by fin_cases s <;> decide) (by fin_cases s <;> decide) (by fin_cases s <;> decide)
            (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
            (fun b b' h => by simp [h (s + 6) (by simp)]) (fun b b' h => by simp [h (s + 4) (by simp)])
            (fun b b' h => by simp [h s (by simp), h (s + 1) (by simp)])
            (fun b b' h => by simp [h (s + 2) (by simp), h (s + 3) (by simp)])
            (fun b => hmk_bit b _) (fun b => hmk_bit b _) (fun b => hmk_bit b _) (fun b => hmk_bit b _)
            (fun b => by
              by_cases hp1 : ∏ i : Fin 7, (if (if o i then b (i + 6) || b i else b (i + 6) && b i) then (1 : ℝ) else 0) = 1
              · rw [hp1]
                have e0 := hallH b hp1 0; rw [hF 0 (by decide)] at e0; simp [add_zero] at e0
                have e1 := hallH b hp1 1; rw [hF 1 (by decide)] at e1; simp at e1
                have e3 := hallH b hp1 3; rw [hF 3 (by decide)] at e3; simp [show s + 3 + 6 = s + 2 by fin_cases s <;> decide] at e3
                have e4 := hallH b hp1 4; rw [hF 4 (by decide)] at e4; simp at e4
                simp [e0.1, e0.2, e1.2, e3.1, e3.2, e4.2]
              · rw [hprodH_zero b hp1]; positivity)
            (fun b => by
              by_cases hp1 : ∏ i : Fin 7, (if (if o i then b (i + 6) || b i else b (i + 6) && b i) then (0 : ℝ) else 1) = 1
              · rw [hp1]
                have e1 := hallT' b hp1 1; rw [hF 1 (by decide)] at e1; simp [show s + 1 + 6 = s by fin_cases s <;> decide] at e1
                have e3 := hallT' b hp1 3; rw [hF 3 (by decide)] at e3; simp [show s + 3 + 6 = s + 2 by fin_cases s <;> decide] at e3
                have e5 := hallT' b hp1 5; rw [hT 5 (by decide)] at e5; simp [show s + 5 + 6 = s + 4 by fin_cases s <;> decide] at e5
                have e6 := hallT' b hp1 6; rw [hT 6 (by decide)] at e6; simp at e6
                cases h0 : b s <;> cases h2 : b (s + 2) <;> simp [h0, h2, e1, e3, e5.1, e6.2]
              · rw [hprodT_zero b hp1]
                exact mul_nonneg (mul_nonneg (mul_nonneg (hbit_nn _) (hbit_nn _)) (hbit_nn _)) (hbit_nn _))
        · -- a=6: F F F F F F T -> factors: s+6, s+5, (s,s+1), (s+2,s+3)
          refine h1 (fun b => if b (s + 6) then 1 else 0) (fun b => if b (s + 5) then 1 else 0)
            (fun b => if b s && b (s + 1) then 1 else 0) (fun b => if b (s + 2) && b (s + 3) then 1 else 0)
            (fun b => 1 - if b (s + 6) then 1 else 0) (fun b => 1 - if b (s + 5) then 1 else 0)
            (fun b => 1 - if b s && b (s + 1) then 1 else 0) (fun b => 1 - if b (s + 2) && b (s + 3) then 1 else 0)
            {s + 6} {s + 5} {s, s + 1} {s + 2, s + 3}
            (by fin_cases s <;> decide) (by fin_cases s <;> decide) (by fin_cases s <;> decide)
            (by fin_cases s <;> decide) (by fin_cases s <;> decide) (by fin_cases s <;> decide)
            (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
            (fun b b' h => by simp [h (s + 6) (by simp)]) (fun b b' h => by simp [h (s + 5) (by simp)])
            (fun b b' h => by simp [h s (by simp), h (s + 1) (by simp)])
            (fun b b' h => by simp [h (s + 2) (by simp), h (s + 3) (by simp)])
            (fun b => hmk_bit b _) (fun b => hmk_bit b _) (fun b => hmk_bit b _) (fun b => hmk_bit b _)
            (fun b => by
              by_cases hp1 : ∏ i : Fin 7, (if (if o i then b (i + 6) || b i else b (i + 6) && b i) then (1 : ℝ) else 0) = 1
              · rw [hp1]
                have e0 := hallH b hp1 0; rw [hF 0 (by decide)] at e0; simp [add_zero] at e0
                have e1 := hallH b hp1 1; rw [hF 1 (by decide)] at e1; simp at e1
                have e3 := hallH b hp1 3; rw [hF 3 (by decide)] at e3; simp [show s + 3 + 6 = s + 2 by fin_cases s <;> decide] at e3
                have e5 := hallH b hp1 5; rw [hF 5 (by decide)] at e5; simp at e5
                simp [e0.1, e0.2, e1.2, e3.1, e3.2, e5.2]
              · rw [hprodH_zero b hp1]; positivity)
            (fun b => by
              by_cases hp1 : ∏ i : Fin 7, (if (if o i then b (i + 6) || b i else b (i + 6) && b i) then (0 : ℝ) else 1) = 1
              · rw [hp1]
                have e1 := hallT' b hp1 1; rw [hF 1 (by decide)] at e1; simp [show s + 1 + 6 = s by fin_cases s <;> decide] at e1
                have e3 := hallT' b hp1 3; rw [hF 3 (by decide)] at e3; simp [show s + 3 + 6 = s + 2 by fin_cases s <;> decide] at e3
                have e6 := hallT' b hp1 6; rw [hT 6 (by decide)] at e6; simp [show s + 6 + 6 = s + 5 by fin_cases s <;> decide] at e6
                cases h0 : b s <;> cases h2 : b (s + 2) <;> simp [h0, h2, e1, e3, e6.1, e6.2]
              · rw [hprodT_zero b hp1]
                exact mul_nonneg (mul_nonneg (mul_nonneg (hbit_nn _) (hbit_nn _)) (hbit_nn _)) (hbit_nn _))
      -- Deduce the contiguous block `a ∈ {1..6}` from `forced.card < 4`!
      have hbad (a1 a2 a3 : Fin 7)
          (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3)
          (h01 : (6 : Fin 7) ≠ a1) (h02 : (6 : Fin 7) ≠ a2) (h03 : (6 : Fin 7) ≠ a3)
          (ht1 : o (s + a1) ≠ o (s + (a1 + 1)))
          (ht2 : o (s + a2) ≠ o (s + (a2 + 1)))
          (ht3 : o (s + a3) ≠ o (s + (a3 + 1))) : False := by
        have hsub : ({s + 6, s + a1, s + a2, s + a3} : Finset (Fin 7)) ⊆ forced := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hx with rfl | rfl | rfl | rfl
          · rw [show s + 6 + 1 = s by fin_cases s <;> decide, hs_prev, hs_0]; decide
          · rwa [← add_assoc] at ht1
          · rwa [← add_assoc] at ht2
          · rwa [← add_assoc] at ht3
        have hc4 : ({s + 6, s + a1, s + a2, s + a3} : Finset (Fin 7)).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
              Finset.card_insert_of_notMem (by simp [h12, h13]),
              Finset.card_pair (by simpa using h23)]
        have := Finset.card_le_card hsub; omega
      have hmk_bad (k1 k2 k3 : Fin 7) (hd : k1 ≠ k2 ∧ k1 ≠ k3 ∧ k2 ≠ k3 ∧ (6 : Fin 7) ≠ k1 ∧ (6 : Fin 7) ≠ k2 ∧ (6 : Fin 7) ≠ k3)
          (ht1 : o (s + k1) ≠ o (s + (k1 + 1)))
          (ht2 : o (s + k2) ≠ o (s + (k2 + 1)))
          (ht3 : o (s + k3) ≠ o (s + (k3 + 1))) : False :=
        hbad k1 k2 k3 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 ht1 ht2 ht3
      -- Case-split the 5 bits `(o (s+1), ..., o (s+5))`: 6 valid blocks, 26 impossible via `hmk_bad`.
      have hs0 : o (s + 0) = false := by simpa using hs_0
      have hs6 : o (s + 6) = true := hs_prev
      have hne_of {x y : Fin 7} {bx by_ : Bool} (hx : o x = bx) (hy : o y = by_) (hxy : bx ≠ by_) : o x ≠ o y := by
        rw [hx, hy]; exact hxy
      cases h1 : o (s + 1) <;> cases h2 : o (s + 2) <;> cases h3 : o (s + 3) <;>
        cases h4 : o (s + 4) <;> cases h5 : o (s + 5)
      · exact hblock 6 (by decide) (by decide)
          (fun k hk => by fin_cases k <;> simp only [Fin.isValue, hs0, h1, h2, h3, h4, h5] <;> first | trivial | omega)
          (fun k hk => by fin_cases k <;> simp only [Fin.isValue, hs6] <;> first | trivial | omega)
      · exact hblock 5 (by decide) (by decide)
          (fun k hk => by fin_cases k <;> simp only [Fin.isValue, hs0, h1, h2, h3, h4] <;> first | trivial | omega)
          (fun k hk => by fin_cases k <;> simp only [Fin.isValue, h5, hs6] <;> first | trivial | omega)
      · exact (hmk_bad 3 4 5 (by decide) (hne_of h3 h4 (by decide)) (hne_of h4 h5 (by decide)) (hne_of h5 hs6 (by decide))).elim
      · exact hblock 4 (by decide) (by decide)
          (fun k hk => by fin_cases k <;> simp only [Fin.isValue, hs0, h1, h2, h3] <;> first | trivial | omega)
          (fun k hk => by fin_cases k <;> simp only [Fin.isValue, h4, h5, hs6] <;> first | trivial | omega)
      · exact (hmk_bad 2 3 5 (by decide) (hne_of h2 h3 (by decide)) (hne_of h3 h4 (by decide)) (hne_of h5 hs6 (by decide))).elim
      · exact (hmk_bad 2 3 4 (by decide) (hne_of h2 h3 (by decide)) (hne_of h3 h4 (by decide)) (hne_of h4 h5 (by decide))).elim
      · exact (hmk_bad 2 4 5 (by decide) (hne_of h2 h3 (by decide)) (hne_of h4 h5 (by decide)) (hne_of h5 hs6 (by decide))).elim
      · exact hblock 3 (by decide) (by decide)
          (fun k hk => by fin_cases k <;> simp only [Fin.isValue, hs0, h1, h2] <;> first | trivial | omega)
          (fun k hk => by fin_cases k <;> simp only [Fin.isValue, h3, h4, h5, hs6] <;> first | trivial | omega)
      · exact (hmk_bad 1 2 5 (by decide) (hne_of h1 h2 (by decide)) (hne_of h2 h3 (by decide)) (hne_of h5 hs6 (by decide))).elim
      · exact (hmk_bad 1 2 4 (by decide) (hne_of h1 h2 (by decide)) (hne_of h2 h3 (by decide)) (hne_of h4 h5 (by decide))).elim
      · exact (hmk_bad 1 2 3 (by decide) (hne_of h1 h2 (by decide)) (hne_of h2 h3 (by decide)) (hne_of h3 h4 (by decide))).elim
      · exact (hmk_bad 1 2 3 (by decide) (hne_of h1 h2 (by decide)) (hne_of h2 h3 (by decide)) (hne_of h3 h4 (by decide))).elim
      · exact (hmk_bad 1 3 5 (by decide) (hne_of h1 h2 (by decide)) (hne_of h3 h4 (by decide)) (hne_of h5 hs6 (by decide))).elim
      · exact (hmk_bad 1 3 4 (by decide) (hne_of h1 h2 (by decide)) (hne_of h3 h4 (by decide)) (hne_of h4 h5 (by decide))).elim
      · exact (hmk_bad 1 4 5 (by decide) (hne_of h1 h2 (by decide)) (hne_of h4 h5 (by decide)) (hne_of h5 hs6 (by decide))).elim
      · exact hblock 2 (by decide) (by decide)
          (fun k hk => by fin_cases k <;> simp only [Fin.isValue, hs0, h1] <;> first | trivial | omega)
          (fun k hk => by fin_cases k <;> simp only [Fin.isValue, h2, h3, h4, h5, hs6] <;> first | trivial | omega)
      · exact (hmk_bad 0 1 5 (by decide) (hne_of hs0 h1 (by decide)) (hne_of h1 h2 (by decide)) (hne_of h5 hs6 (by decide))).elim
      · exact (hmk_bad 0 1 4 (by decide) (hne_of hs0 h1 (by decide)) (hne_of h1 h2 (by decide)) (hne_of h4 h5 (by decide))).elim
      · exact (hmk_bad 0 1 3 (by decide) (hne_of hs0 h1 (by decide)) (hne_of h1 h2 (by decide)) (hne_of h3 h4 (by decide))).elim
      · exact (hmk_bad 0 1 3 (by decide) (hne_of hs0 h1 (by decide)) (hne_of h1 h2 (by decide)) (hne_of h3 h4 (by decide))).elim
      · exact (hmk_bad 0 1 2 (by decide) (hne_of hs0 h1 (by decide)) (hne_of h1 h2 (by decide)) (hne_of h2 h3 (by decide))).elim
      · exact (hmk_bad 0 1 2 (by decide) (hne_of hs0 h1 (by decide)) (hne_of h1 h2 (by decide)) (hne_of h2 h3 (by decide))).elim
      · exact (hmk_bad 0 1 2 (by decide) (hne_of hs0 h1 (by decide)) (hne_of h1 h2 (by decide)) (hne_of h2 h3 (by decide))).elim
      · exact (hmk_bad 0 1 2 (by decide) (hne_of hs0 h1 (by decide)) (hne_of h1 h2 (by decide)) (hne_of h2 h3 (by decide))).elim
      · exact (hmk_bad 0 2 5 (by decide) (hne_of hs0 h1 (by decide)) (hne_of h2 h3 (by decide)) (hne_of h5 hs6 (by decide))).elim
      · exact (hmk_bad 0 2 4 (by decide) (hne_of hs0 h1 (by decide)) (hne_of h2 h3 (by decide)) (hne_of h4 h5 (by decide))).elim
      · exact (hmk_bad 0 2 3 (by decide) (hne_of hs0 h1 (by decide)) (hne_of h2 h3 (by decide)) (hne_of h3 h4 (by decide))).elim
      · exact (hmk_bad 0 2 3 (by decide) (hne_of hs0 h1 (by decide)) (hne_of h2 h3 (by decide)) (hne_of h3 h4 (by decide))).elim
      · exact (hmk_bad 0 3 5 (by decide) (hne_of hs0 h1 (by decide)) (hne_of h3 h4 (by decide)) (hne_of h5 hs6 (by decide))).elim
      · exact (hmk_bad 0 3 4 (by decide) (hne_of hs0 h1 (by decide)) (hne_of h3 h4 (by decide)) (hne_of h4 h5 (by decide))).elim
      · exact (hmk_bad 0 4 5 (by decide) (hne_of hs0 h1 (by decide)) (hne_of h4 h5 (by decide)) (hne_of h5 hs6 (by decide))).elim
      · exact hblock 1 (by decide) (by decide)
          (fun k hk => by fin_cases k <;> simp only [Fin.isValue, hs0] <;> first | trivial | omega)
          (fun k hk => by fin_cases k <;> simp only [Fin.isValue, h1, h2, h3, h4, h5, hs6] <;> first | trivial | omega)
  -- Conclude `min (headPoly p t) (tailPoly p t) < w` from `47 / 10000 < ((2197 / 8000) / 4)^2`!
  have hw_ge : (2197 : ℝ) / 8000 * ((1 : ℝ) / 2) ^ 2 ≤ w := hw.2 (sharp_const_mem 2)
  have hH_nn : 0 ≤ headPoly p t := by simpa [col, unanimous, headPoly, avg, face] using col_nn p t Finset.univ true
  have hT_nn : 0 ≤ tailPoly p t := by simpa [col, unanimous, tailPoly, avg, face] using col_nn p t Finset.univ false
  have hprod : headPoly p t * tailPoly p t ≤ 47 / 10000 :=
    (mul_le_mul hcol_H hcol_T hT_nn (hH_nn.trans hcol_H)).trans hmul_47
  have hsq : min (headPoly p t) (tailPoly p t) ^ 2 ≤ 47 / 10000 := by
    have h0 : 0 ≤ min (headPoly p t) (tailPoly p t) := le_min hH_nn hT_nn
    calc min (headPoly p t) (tailPoly p t) ^ 2
        = min (headPoly p t) (tailPoly p t) * min (headPoly p t) (tailPoly p t) := sq _
      _ ≤ headPoly p t * tailPoly p t := mul_le_mul (min_le_left _ _) (min_le_right _ _) h0 hH_nn
      _ ≤ 47 / 10000 := hprod
  have hlt_sq : (47 / 10000 : ℝ) < ((2197 / 8000 : ℝ) * (1 / 2 : ℝ) ^ 2) ^ 2 := by norm_num
  have htot : min (headPoly p t) (tailPoly p t) ^ 2 < w ^ 2 :=
    (hsq.trans_lt hlt_sq).trans_le (pow_le_pow_left₀ (by positivity) hw_ge 2)
  nlinarith [le_min hH_nn hT_nn]

set_option maxHeartbeats 800000 in
/-- Every `C₃ + C₄` 7-player profile scores at most `w_2 = max groupPairsValues 2`! -/
theorem c3c4_floorPay_le (p : Seven.Bias) (t : Seven.Tab) (hc : IsC3C4 p) {w : ℝ}
    (hw : IsGreatest (groupPairsValues 2) w) :
    min (headPoly p t) (tailPoly p t) ≤ w := by
  classical
  obtain ⟨v, hv_inj, hadj⟩ := hc
  let C3 : Finset (Fin 7) := {v 0, v 1, v 2}
  let I2 : Finset (Fin 7) := {v 3, v 5}
  have hdisj : Disjoint I2 C3 := Finset.disjoint_left.mpr fun x hx hC => by
    simp only [I2, C3, Finset.mem_insert, Finset.mem_singleton] at hx hC
    rcases hx with rfl | rfl <;> rcases hC with h | h | h
    all_goals exact absurd (hv_inj h) (by decide)
  have hII : ∀ i ∈ I2, ∀ j ∈ I2, ¬ Adj p i j := by
    intro i hi j hj hij
    simp only [I2, Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact hij.ne rfl
    · have := (hadj 3 5).mp hij; simp at this
    · have := (hadj 5 3).mp hij; simp at this
    · exact hij.ne rfl
  have hI_C : ∀ i ∈ I2, ∀ r ∈ C3, ¬ Adj p i r := by
    intro i hi r hr hir
    simp only [I2, C3, Finset.mem_insert, Finset.mem_singleton] at hi hr
    rcases hi with rfl | rfl <;> rcases hr with rfl | rfl | rfl
    all_goals have := (hadj _ _).mp hir; simp at this
  let a0 := avg p (fun z => face true (t (v 3) fun d => z d.val))
  let a2 := avg p (fun z => face true (t (v 5) fun d => z d.val))
  have ha0 : a0 ∈ Set.Icc (0 : ℝ) 1 := avg_face_range p t true (v 3)
  have ha2 : a2 ∈ Set.Icc (0 : ℝ) 1 := avg_face_range p t true (v 5)
  let b : I := ⟨(a0 + a2) / 2, by linarith [ha0.1, ha2.1], by linarith [ha0.2, ha2.2]⟩
  have hcol_le (bl : Bool) : col p t Finset.univ bl ≤ (if bl then (b : ℝ) ^ 2 else (1 - (b : ℝ)) ^ 2) * col p t C3 bl := by
    have h1 := col_mono p t (Finset.subset_univ (I2 ∪ C3)) bl
    have h2 : col p t (I2 ∪ C3) bl =
        (∏ i ∈ I2, avg p (fun z => face bl (t i fun d => z d.val))) * col p t C3 bl := by
      unfold col
      have he (z : Outcome 7) : unanimous t (I2 ∪ C3) bl z =
          (∏ i ∈ I2, face bl (t i fun d => z d.val)) * unanimous t C3 bl z := by
        unfold unanimous; exact Finset.prod_union hdisj
      rw [show unanimous t (I2 ∪ C3) bl = fun z =>
          (∏ i ∈ I2, face bl (t i fun d => z d.val)) * unanimous t C3 bl z from funext he]
      exact indep_avg p hdisj hII hI_C _ (fun i _ z u hz => congrArg (face bl) (congrArg (t i) (funext fun d => hz d.val ⟨i, Finset.mem_singleton_self _, d.property⟩)))
        (fun z u hz => Finset.prod_congr rfl fun r hr => congrArg (face bl) (congrArg (t r) (funext fun d => hz d.val ⟨r, hr, d.property⟩)))
    have hv35 : v 3 ≠ v 5 := fun h => absurd (hv_inj h) (by decide)
    rw [h2, Finset.prod_pair hv35] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (col_nn p t C3 bl))
    cases bl
    · simp only [Bool.false_eq_true, ↓reduceIte, avg_face_compl]
      have : (1 - a0) * (1 - a2) ≤ (1 - (b : ℝ)) ^ 2 := by dsimp only [b]; linarith only [sq_nonneg (a0 - a2)]
      exact this
    · simp only [↓reduceIte]
      have : a0 * a2 ≤ (b : ℝ) ^ 2 := by dsimp only [b]; linarith only [sq_nonneg (a0 - a2)]
      exact this
  -- Reduce `C3` to a 3-edge binary profile `(q3, t3)` on `Fin 3`!
  let v3 : Fin 3 → Fin 7 := fun i => v ⟨i.val, by omega⟩
  have hv3_inj : Function.Injective v3 := fun i j h => by
    have := hv_inj h; exact Fin.ext (congrArg (Fin.val (n := 7)) this)
  have hC3_eq : C3 = Finset.univ.image v3 := by
    ext x; simp only [C3, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [v3]
  let pair3 (i j : Fin 3) (h : i ≠ j) : Die 3 := ⟨{i, j}, Finset.card_pair h⟩
  let e3 : Fin 3 → Die 3 := ![pair3 0 1 (by decide), pair3 1 2 (by decide), pair3 2 0 (by decide)]
  have he3_inj : Function.Injective e3 := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; decide)
  let E3 : Finset (Die 3) := Finset.univ.image e3
  have hcovE3 : BinaryReduction.Sparse.Covers E3 := fun i => by
    fin_cases i
    · exact ⟨e3 0, Finset.mem_image_of_mem e3 (Finset.mem_univ 0), by simp [e3, pair3]⟩
    · exact ⟨e3 0, Finset.mem_image_of_mem e3 (Finset.mem_univ 0), by simp [e3, pair3]⟩
    · exact ⟨e3 1, Finset.mem_image_of_mem e3 (Finset.mem_univ 1), by simp [e3, pair3]⟩
  have hcov3 : ∀ d ∈ liveIn p C3, ∃ dm ∈ E3, dm.val.image v3 = d.val := by
    intro d hd
    have hdl := (Finset.mem_filter.mp hd).1
    have hds := (Finset.mem_filter.mp hd).2
    obtain ⟨x, y, hxy, hdeq⟩ := Finset.card_eq_two.mp d.property
    have hxC : x ∈ C3 := hds (by rw [hdeq]; simp)
    have hyC : y ∈ C3 := hds (by rw [hdeq]; simp)
    rw [hC3_eq] at hxC hyC
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxC
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyC
    fin_cases i <;> fin_cases j
    · exact (hxy rfl).elim
    · exact ⟨e3 0, Finset.mem_image_of_mem e3 (Finset.mem_univ 0), by rw [hdeq]; simp [e3, pair3]⟩
    · exact ⟨e3 2, Finset.mem_image_of_mem e3 (Finset.mem_univ 2), by rw [hdeq]; simp [e3, pair3]; exact Finset.pair_comm _ _⟩
    · exact ⟨e3 0, Finset.mem_image_of_mem e3 (Finset.mem_univ 0), by rw [hdeq]; simp [e3, pair3]; exact Finset.pair_comm _ _⟩
    · exact (hxy rfl).elim
    · exact ⟨e3 1, Finset.mem_image_of_mem e3 (Finset.mem_univ 1), by rw [hdeq]; simp [e3, pair3]⟩
    · exact ⟨e3 2, Finset.mem_image_of_mem e3 (Finset.mem_univ 2), by rw [hdeq]; simp [e3, pair3]⟩
    · exact ⟨e3 1, Finset.mem_image_of_mem e3 (Finset.mem_univ 1), by rw [hdeq]; simp [e3, pair3]; exact Finset.pair_comm _ _⟩
    · exact (hxy rfl).elim
  obtain ⟨q3, t3, ht3, hlive3, hH3_le, hT3_le⟩ :=
    reduce_to_binK p t v3 hv3_inj hC3_eq E3 hcovE3 hcov3
  have hH_tot : headPoly p t ≤ (b : ℝ) ^ 2 * headPoly q3 t3 :=
    (by simpa [col, unanimous, headPoly, avg, face] using hcol_le true : headPoly p t ≤ _).trans
      (mul_le_mul_of_nonneg_left hH3_le (sq_nonneg _))
  have hT_tot : tailPoly p t ≤ (1 - (b : ℝ)) ^ 2 * tailPoly q3 t3 :=
    (by simpa [col, unanimous, tailPoly, avg, face] using hcol_le false : tailPoly p t ≤ _).trans
      (mul_le_mul_of_nonneg_left hT3_le (sq_nonneg _))
  -- If `H₃ * T₃ ≤ 1 / 16`, then `(b² H₃)((1-b)² T₃) ≤ 1/256 < ((2197/8000)/4)² ≤ w²`!
  have hkill_16 (h16 : headPoly q3 t3 * tailPoly q3 t3 ≤ 1 / 16) :
      min (headPoly p t) (tailPoly p t) ≤ w := by
    have hw_ge : (2197 : ℝ) / 8000 * ((1 : ℝ) / 2) ^ 2 ≤ w := hw.2 (sharp_const_mem 2)
    have hbp : ((b : ℝ) * (1 - (b : ℝ))) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg b.property.1 (sub_nonneg.mpr b.property.2)) pq_le_quarter 2
    have hH0 : 0 ≤ headPoly p t := by simpa [col, unanimous, headPoly, avg, face] using col_nn p t Finset.univ true
    have hT0 : 0 ≤ tailPoly p t := by simpa [col, unanimous, tailPoly, avg, face] using col_nn p t Finset.univ false
    have hH30 : 0 ≤ headPoly q3 t3 := by simpa [col, unanimous, headPoly, avg, face] using col_nn q3 t3 Finset.univ true
    have hT30 : 0 ≤ tailPoly q3 t3 := by simpa [col, unanimous, tailPoly, avg, face] using col_nn q3 t3 Finset.univ false
    have hsq : min (headPoly p t) (tailPoly p t) ^ 2 ≤ 1 / 256 := by
      have hm := mul_le_mul ((min_le_left (headPoly p t) (tailPoly p t)).trans hH_tot)
        ((min_le_right (headPoly p t) (tailPoly p t)).trans hT_tot)
        (le_min hH0 hT0) (mul_nonneg (sq_nonneg _) hH30)
      have heq : ((b : ℝ) ^ 2 * headPoly q3 t3) * ((1 - (b : ℝ)) ^ 2 * tailPoly q3 t3) =
          ((b : ℝ) * (1 - (b : ℝ))) ^ 2 * (headPoly q3 t3 * tailPoly q3 t3) := by ring
      have hb1 := mul_le_mul hbp h16 (mul_nonneg hH30 hT30) (by norm_num)
      rw [← sq] at hm; linarith only [hm, heq, hb1]
    have hlt_sq : (1 / 256 : ℝ) < ((2197 / 8000 : ℝ) * (1 / 2 : ℝ) ^ 2) ^ 2 := by norm_num
    have htot := (hsq.trans_lt hlt_sq).trans_le (pow_le_pow_left₀ (by positivity) hw_ge 2)
    nlinarith [le_min hH0 hT0]
  -- Extract the 3 binary monotone gates on `C₃`!
  obtain ⟨z0, hz0, _⟩ := avg_pos (p := q3) (g := fun _ => 1) (by rw [avg_one]; exact zero_lt_one)
  let base (x : Fin 3 → Bool) : Outcome 3 := fun d =>
    if h : ∃ i : Fin 3, e3 i = d then x h.choose else z0 d
  let g (i : Fin 3) (u w' : Bool) : Bool :=
    decide ((t3 i fun d => base (Function.update (Function.update (fun _ => false) (i + 2) u) i w') d.val : ℝ) = 1)
  have hinc (i j : Fin 3) (hm : i ∈ (e3 j).val) : j = i + 2 ∨ j = i := by
    fin_cases i <;> fin_cases j <;> simp [e3, pair3] at hm ⊢
  have hg_mono (i : Fin 3) : ∀ a a' b' b'', (a = true → a' = true) → (b' = true → b'' = true) →
      g i a b' = true → g i a' b'' = true := fun a a' b' b'' ha hb hg => by
    simp only [g, decide_eq_true_eq] at hg ⊢
    have hne : i + 2 ≠ i := by fin_cases i <;> decide
    have hm := @ht3.1 i (fun d => base (Function.update (Function.update (fun _ => false) (i + 2) a) i b') d.val)
      (fun d => base (Function.update (Function.update (fun _ => false) (i + 2) a') i b'') d.val) (fun d => by
      by_cases h : ∃ j : Fin 3, e3 j = d.val
      · simp only [base, h, ↓reduceDIte]
        rcases hinc i h.choose ((Exists.choose_spec h).symm ▸ d.property) with h2 | h0
        · rw [h2]; simp only [Function.update_of_ne hne, Function.update_self]; cases a; · exact Bool.false_le _
          · rw [ha rfl]
        · rw [h0]; simp only [Function.update_self]; cases b'; · exact Bool.false_le _
          · rw [hb rfl]
      · simp only [base, h, ↓reduceDIte]; exact le_rfl)
    exact le_antisymm (t3 i _).property.2 (hg ▸ hm)
  let pr : Fin 3 → ℝ := fun i => (q3 (e3 i) : ℝ)
  have hpr (i : Fin 3) : pr i ∈ Set.Icc (0 : ℝ) 1 := (q3 (e3 i)).property
  have hsum_eq (bl : Bool) :
      avg q3 (fun z => ∏ i : Fin 3, face bl (t3 i fun d => z d.val)) =
      ∑ x0 : Bool, ∑ x1 : Bool, ∑ x2 : Bool,
        (if x0 then pr 0 else 1 - pr 0) * (if x1 then pr 1 else 1 - pr 1) * (if x2 then pr 2 else 1 - pr 2) *
        (if bl then (if g 0 x2 x0 && g 1 x0 x1 && g 2 x1 x2 then 1 else 0)
               else (if (!g 0 x2 x0) && (!g 1 x0 x1) && (!g 2 x1 x2) then 1 else 0)) := by
    rw [avg_eq_sum_over_edges E3 q3]
    let eB : (Fin 3 → Bool) ≃ (E3 → Bool) :=
      { toFun := fun x d => x (Finset.mem_image.mp d.2).choose
        invFun := fun x i => x ⟨e3 i, Finset.mem_image_of_mem e3 (Finset.mem_univ i)⟩
        left_inv := fun x => funext fun i => by
          dsimp only; congr 1; exact he3_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem e3 (Finset.mem_univ i))).choose_spec.2)
        right_inv := fun x => funext fun ⟨d, hd⟩ => by
          dsimp only; congr 1; exact Subtype.ext ((Finset.mem_image.mp hd).choose_spec.2) }
    rw [← Equiv.sum_comp eB]
    let e3t : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
      { toFun := fun ⟨a, b', c⟩ => ![a, b', c], invFun := fun x => (x 0, x 1, x 2),
        left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun x => funext fun i => by fin_cases i <;> rfl }
    rw [← Equiv.sum_comp e3t]
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro x0 _
    apply Finset.sum_congr rfl; intro x1 _
    apply Finset.sum_congr rfl; intro x2 _
    let x : Fin 3 → Bool := ![x0, x1, x2]
    have hmu : (∏ d : E3, prob (q3 d.1) (eB x d)) =
        (if x0 then pr 0 else 1 - pr 0) * (if x1 then pr 1 else 1 - pr 1) * (if x2 then pr 2 else 1 - pr 2) := by
      let eIdx : Fin 3 ≃ E3 :=
        { toFun := fun i => ⟨e3 i, Finset.mem_image_of_mem e3 (Finset.mem_univ i)⟩
          invFun := fun d => (Finset.mem_image.mp d.2).choose
          left_inv := fun i => he3_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem e3 (Finset.mem_univ i))).choose_spec.2)
          right_inv := fun d => Subtype.ext ((Finset.mem_image.mp d.2).choose_spec.2) }
      rw [← Equiv.prod_comp eIdx, Fin.prod_univ_three]
      have hv (i : Fin 3) : eB x (eIdx i) = x i := by
        dsimp only [eB, eIdx]; exact congrArg x (he3_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem e3 (Finset.mem_univ i))).choose_spec.2))
      change prob (q3 (e3 0)) (eB x (eIdx 0)) * prob (q3 (e3 1)) (eB x (eIdx 1)) * prob (q3 (e3 2)) (eB x (eIdx 2)) = _
      rw [hv 0, hv 1, hv 2]; cases x0 <;> cases x1 <;> cases x2 <;> simp [prob, pr, x]
    let qB : Die 3 → I := fun d => if h : d ∈ E3 then (if eB x ⟨d, h⟩ then 1 else 0) else q3 d
    have hpure : avg qB (fun z => ∏ i : Fin 3, face bl (t3 i fun d => z d.val)) =
        if bl then (if g 0 x2 x0 && g 1 x0 x1 && g 2 x1 x2 then 1 else 0)
              else (if (!g 0 x2 x0) && (!g 1 x0 x1) && (!g 2 x1 x2) then 1 else 0) := by
      have hc (z : Outcome 3) (hz : 0 < mass qB z) : z = base x := by
        funext d; by_cases hd : d ∈ E3
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
          dsimp only [base]; rw [dif_pos (⟨i, rfl⟩ : ∃ j, e3 j = e3 i), show (⟨i, rfl⟩ : ∃ j, e3 j = e3 i).choose = i from he3_inj (Exists.choose_spec (⟨i, rfl⟩ : ∃ j, e3 j = e3 i))]
          have hs := support.mp hz (e3 i); dsimp only [qB] at hs; rw [dif_pos hd] at hs
          have hv : eB x ⟨e3 i, hd⟩ = x i := by dsimp only [eB]; exact congrArg x (he3_inj ((Finset.mem_image.mp hd).choose_spec.2))
          rw [hv] at hs; cases hx : x i <;> cases hzi : z (e3 i) <;> simp [hx, hzi, prob] at hs ⊢
        · dsimp only [base]; rw [dif_neg fun ⟨i, hi⟩ => hd (hi ▸ Finset.mem_image_of_mem e3 (Finset.mem_univ i))]
          have hs := support.mp hz d; dsimp only [qB] at hs; rw [dif_neg hd] at hs
          have hdead : d ∉ live q3 := fun hl => hd (hlive3 hl); rw [mem_live] at hdead; push Not at hdead
          rcases (q3 d).property.1.eq_or_lt with h0 | h0
          · have h0' : z0 d = false := by have h' := support.mp hz0 d; cases h : z0 d <;> simp [h, prob, ← h0] at h' ⊢
            have h' : z d = false := by cases h : z d <;> simp [h, prob, ← h0] at hs ⊢
            rw [h', h0']
          · have h1 : (q3 d : ℝ) = 1 := le_antisymm (q3 d).property.2 (hdead h0)
            have h0' : z0 d = true := by have h' := support.mp hz0 d; cases h : z0 d <;> simp [h, prob, h1] at h' ⊢
            have h' : z d = true := by cases h : z d <;> simp [h, prob, h1] at hs ⊢
            rw [h', h0']
      change ∑ z, mass qB z * (∏ i : Fin 3, face bl (t3 i fun d => z d.val)) = _
      have hs : ∑ z, mass qB z * (∏ i : Fin 3, face bl (t3 i fun d => z d.val)) =
          ∑ z, mass qB z * (∏ i : Fin 3, face bl (t3 i fun d => base x d.val)) :=
        Finset.sum_congr rfl fun z _ => by
          rcases (mass_good qB z).eq_or_lt with h0 | hp'
          · rw [← h0, zero_mul, zero_mul]
          · rw [hc z hp']
      rw [hs, ← Finset.sum_mul, show ∑ z, mass qB z = 1 by simpa [avg] using avg_one qB, one_mul, Fin.prod_univ_three]
      have hfi (i : Fin 3) : (t3 i fun d => base x d.val : ℝ) = if g i (x (i + 2)) (x i) then 1 else 0 := by
        have heq_s : (fun d : SeenDie 3 i => base x d.val) =
            (fun d : SeenDie 3 i => base (Function.update (Function.update (fun _ => false) (i + 2) (x (i + 2))) i (x i)) d.val) := by
          funext d; dsimp only [base]; split_ifs with h
          · have hne : i + 2 ≠ i := by fin_cases i <;> decide
            rcases hinc i h.choose ((Exists.choose_spec h).symm ▸ d.property) with h2 | h0
            · rw [h2]; simp [Function.update_of_ne hne]
            · rw [h0]; simp
          · rfl
        rw [heq_s]
        rcases ht3.2 i (fun d => base (Function.update (Function.update (fun _ => false) (i + 2) (x (i + 2))) i (x i)) d.val) with h0 | h1
        · simp [g, h0]
        · simp [g, h1]
      have : (0 : Fin 3) + 2 = 2 := by decide
      have : (1 : Fin 3) + 2 = 0 := by decide
      have : (2 : Fin 3) + 2 = 1 := by decide
      cases bl <;> simp only [face, Bool.false_eq_true, ↓reduceIte, hfi 0, hfi 1, hfi 2,
          x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, *] <;>
        cases g 0 x2 x0 <;> cases g 1 x0 x1 <;> cases g 2 x1 x2 <;> norm_num
    change (∏ d : E3, prob (q3 d.1) (eB x d)) * avg qB (fun z => ∏ i : Fin 3, face bl (t3 i fun d => z d.val)) = _
    rw [hmu, hpure]
  have hH3_eq : headPoly q3 t3 =
      ∑ x0 : Bool, ∑ x1 : Bool, ∑ x2 : Bool,
        (if x0 then pr 0 else 1 - pr 0) * (if x1 then pr 1 else 1 - pr 1) * (if x2 then pr 2 else 1 - pr 2) *
        (if g 0 x2 x0 && g 1 x0 x1 && g 2 x1 x2 then 1 else 0) := by
    simpa [avg, headPoly, face] using hsum_eq true
  have hT3_eq : tailPoly q3 t3 =
      ∑ x0 : Bool, ∑ x1 : Bool, ∑ x2 : Bool,
        (if x0 then pr 0 else 1 - pr 0) * (if x1 then pr 1 else 1 - pr 1) * (if x2 then pr 2 else 1 - pr 2) *
        (if (!g 0 x2 x0) && (!g 1 x0 x1) && (!g 2 x1 x2) then 1 else 0) := by
    simpa [avg, tailPoly, face] using hsum_eq false
  -- If any vertex is degenerate on `C₃`, then `H₃ * T₃ ≤ 1/16` via two disjoint factors!
  by_cases hdeg : ∃ i : Fin 3, (∀ y, g i false y = g i true y) ∨ (∀ x, g i x false = g i x true)
  · apply hkill_16
    -- Direct 6-case factorization (one vertex reads 1 edge, the opposite vertex reads the other 2!).
    have hsplit_1_2 (k : Fin 3) (fA : Bool → ℝ) (fB : Bool → Bool → ℝ)
        (hA01 : ∀ x, 0 ≤ fA x ∧ fA x ≤ 1) (hB01 : ∀ x y, 0 ≤ fB x y ∧ fB x y ≤ 1)
        (hH : ∀ x0 x1 x2, (if g 0 x2 x0 && g 1 x0 x1 && g 2 x1 x2 then (1 : ℝ) else 0) ≤
          (match k with | 0 => fA x0 * fB x1 x2 | 1 => fA x1 * fB x0 x2 | 2 => fA x2 * fB x0 x1))
        (hT : ∀ x0 x1 x2, (if (!g 0 x2 x0) && (!g 1 x0 x1) && (!g 2 x1 x2) then (1 : ℝ) else 0) ≤
          (match k with | 0 => (1 - fA x0) * (1 - fB x1 x2) | 1 => (1 - fA x1) * (1 - fB x0 x2) | 2 => (1 - fA x2) * (1 - fB x0 x1))) :
        headPoly q3 t3 * tailPoly q3 t3 ≤ 1 / 16 := by
      rw [hH3_eq, hT3_eq]
      have hw_nn (x0 x1 x2 : Bool) :
          0 ≤ (if x0 then pr 0 else 1 - pr 0) * (if x1 then pr 1 else 1 - pr 1) * (if x2 then pr 2 else 1 - pr 2) := by
        cases x0 <;> cases x1 <;> cases x2 <;>
          exact mul_nonneg (mul_nonneg (by first | exact (hpr 0).1 | exact sub_nonneg.mpr (hpr 0).2)
            (by first | exact (hpr 1).1 | exact sub_nonneg.mpr (hpr 1).2))
            (by first | exact (hpr 2).1 | exact sub_nonneg.mpr (hpr 2).2)
      have hH_nn : 0 ≤ ∑ x0 : Bool, ∑ x1 : Bool, ∑ x2 : Bool,
          (if x0 then pr 0 else 1 - pr 0) * (if x1 then pr 1 else 1 - pr 1) * (if x2 then pr 2 else 1 - pr 2) *
          (if g 0 x2 x0 && g 1 x0 x1 && g 2 x1 x2 then 1 else 0) :=
        Finset.sum_nonneg fun x0 _ => Finset.sum_nonneg fun x1 _ => Finset.sum_nonneg fun x2 _ =>
          mul_nonneg (hw_nn x0 x1 x2) (by split_ifs <;> norm_num)
      have hT_nn : 0 ≤ ∑ x0 : Bool, ∑ x1 : Bool, ∑ x2 : Bool,
          (if x0 then pr 0 else 1 - pr 0) * (if x1 then pr 1 else 1 - pr 1) * (if x2 then pr 2 else 1 - pr 2) *
          (if (!g 0 x2 x0) && (!g 1 x0 x1) && (!g 2 x1 x2) then 1 else 0) :=
        Finset.sum_nonneg fun x0 _ => Finset.sum_nonneg fun x1 _ => Finset.sum_nonneg fun x2 _ =>
          mul_nonneg (hw_nn x0 x1 x2) (by split_ifs <;> norm_num)
      have hstepH :
          (∑ x0 : Bool, ∑ x1 : Bool, ∑ x2 : Bool,
            (if x0 then pr 0 else 1 - pr 0) * (if x1 then pr 1 else 1 - pr 1) * (if x2 then pr 2 else 1 - pr 2) *
            (if g 0 x2 x0 && g 1 x0 x1 && g 2 x1 x2 then 1 else 0)) ≤
          ∑ x0 : Bool, ∑ x1 : Bool, ∑ x2 : Bool,
            (if x0 then pr 0 else 1 - pr 0) * (if x1 then pr 1 else 1 - pr 1) * (if x2 then pr 2 else 1 - pr 2) *
            (match k with | 0 => fA x0 * fB x1 x2 | 1 => fA x1 * fB x0 x2 | 2 => fA x2 * fB x0 x1) := by
        fin_cases k <;> exact Finset.sum_le_sum fun x0 _ => Finset.sum_le_sum fun x1 _ =>
          Finset.sum_le_sum fun x2 _ => mul_le_mul_of_nonneg_left (hH x0 x1 x2) (hw_nn x0 x1 x2)
      have hstepT :
          (∑ x0 : Bool, ∑ x1 : Bool, ∑ x2 : Bool,
            (if x0 then pr 0 else 1 - pr 0) * (if x1 then pr 1 else 1 - pr 1) * (if x2 then pr 2 else 1 - pr 2) *
            (if (!g 0 x2 x0) && (!g 1 x0 x1) && (!g 2 x1 x2) then 1 else 0)) ≤
          ∑ x0 : Bool, ∑ x1 : Bool, ∑ x2 : Bool,
            (if x0 then pr 0 else 1 - pr 0) * (if x1 then pr 1 else 1 - pr 1) * (if x2 then pr 2 else 1 - pr 2) *
            (match k with | 0 => (1 - fA x0) * (1 - fB x1 x2) | 1 => (1 - fA x1) * (1 - fB x0 x2) | 2 => (1 - fA x2) * (1 - fB x0 x1)) := by
        fin_cases k <;> exact Finset.sum_le_sum fun x0 _ => Finset.sum_le_sum fun x1 _ =>
          Finset.sum_le_sum fun x2 _ => mul_le_mul_of_nonneg_left (hT x0 x1 x2) (hw_nn x0 x1 x2)
      have hpair_bd (u v w' : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) (hw' : w' ∈ Set.Icc (0 : ℝ) 1) :
          let mA := (1 - u) * fA false + u * fA true
          let mB := (1 - v) * (1 - w') * fB false false + (1 - v) * w' * fB false true +
                    v * (1 - w') * fB true false + v * w' * fB true true
          (mA * mB) * ((1 - mA) * (1 - mB)) ≤ 1 / 16 := by
        intro mA mB
        have hA0 : 0 ≤ mA := add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) (hA01 false).1) (mul_nonneg hu.1 (hA01 true).1)
        have hA1 : mA ≤ 1 := by
          have := mul_le_mul_of_nonneg_left (hA01 false).2 (sub_nonneg.mpr hu.2)
          have := mul_le_mul_of_nonneg_left (hA01 true).2 hu.1; linarith
        have hB0 : 0 ≤ mB := by
          have := (hB01 false false).1; have := (hB01 false true).1; have := (hB01 true false).1; have := (hB01 true true).1
          have := hu.1; have := hv.1; have := hw'.1; have := sub_nonneg.mpr hv.2; have := sub_nonneg.mpr hw'.2; positivity
        have hB1 : mB ≤ 1 := by
          have c1 := mul_le_mul_of_nonneg_left (hB01 false false).2 (mul_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr hw'.2))
          have c2 := mul_le_mul_of_nonneg_left (hB01 false true).2 (mul_nonneg (sub_nonneg.mpr hv.2) hw'.1)
          have c3 := mul_le_mul_of_nonneg_left (hB01 true false).2 (mul_nonneg hv.1 (sub_nonneg.mpr hw'.2))
          have c4 := mul_le_mul_of_nonneg_left (hB01 true true).2 (mul_nonneg hv.1 hw'.1)
          linarith
        have hp := mul_le_mul (pq_le_quarter (x := mA)) (pq_le_quarter (x := mB)) (mul_nonneg hB0 (sub_nonneg.mpr hB1)) (by norm_num)
        linarith only [hp]
      fin_cases k
      · have eH : ∑ x0 : Bool, ∑ x1 : Bool, ∑ x2 : Bool,
            (if x0 then pr 0 else 1 - pr 0) * (if x1 then pr 1 else 1 - pr 1) * (if x2 then pr 2 else 1 - pr 2) * (fA x0 * fB x1 x2) =
            ((1 - pr 0) * fA false + pr 0 * fA true) *
            ((1 - pr 1) * (1 - pr 2) * fB false false + (1 - pr 1) * pr 2 * fB false true + pr 1 * (1 - pr 2) * fB true false + pr 1 * pr 2 * fB true true) := by
          simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]; ring
        have eT : ∑ x0 : Bool, ∑ x1 : Bool, ∑ x2 : Bool,
            (if x0 then pr 0 else 1 - pr 0) * (if x1 then pr 1 else 1 - pr 1) * (if x2 then pr 2 else 1 - pr 2) * ((1 - fA x0) * (1 - fB x1 x2)) =
            (1 - ((1 - pr 0) * fA false + pr 0 * fA true)) *
            (1 - ((1 - pr 1) * (1 - pr 2) * fB false false + (1 - pr 1) * pr 2 * fB false true + pr 1 * (1 - pr 2) * fB true false + pr 1 * pr 2 * fB true true)) := by
          simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]; ring
        rw [eH] at hstepH; rw [eT] at hstepT
        have hbd := hpair_bd (pr 0) (pr 1) (pr 2) (hpr 0) (hpr 1) (hpr 2)
        exact (mul_le_mul hstepH hstepT hT_nn (hH_nn.trans hstepH)).trans hbd
      · have eH : ∑ x0 : Bool, ∑ x1 : Bool, ∑ x2 : Bool,
            (if x0 then pr 0 else 1 - pr 0) * (if x1 then pr 1 else 1 - pr 1) * (if x2 then pr 2 else 1 - pr 2) * (fA x1 * fB x0 x2) =
            ((1 - pr 1) * fA false + pr 1 * fA true) *
            ((1 - pr 0) * (1 - pr 2) * fB false false + (1 - pr 0) * pr 2 * fB false true + pr 0 * (1 - pr 2) * fB true false + pr 0 * pr 2 * fB true true) := by
          simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]; ring
        have eT : ∑ x0 : Bool, ∑ x1 : Bool, ∑ x2 : Bool,
            (if x0 then pr 0 else 1 - pr 0) * (if x1 then pr 1 else 1 - pr 1) * (if x2 then pr 2 else 1 - pr 2) * ((1 - fA x1) * (1 - fB x0 x2)) =
            (1 - ((1 - pr 1) * fA false + pr 1 * fA true)) *
            (1 - ((1 - pr 0) * (1 - pr 2) * fB false false + (1 - pr 0) * pr 2 * fB false true + pr 0 * (1 - pr 2) * fB true false + pr 0 * pr 2 * fB true true)) := by
          simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]; ring
        rw [eH] at hstepH; rw [eT] at hstepT
        have hbd := hpair_bd (pr 1) (pr 0) (pr 2) (hpr 1) (hpr 0) (hpr 2)
        exact (mul_le_mul hstepH hstepT hT_nn (hH_nn.trans hstepH)).trans hbd
      · have eH : ∑ x0 : Bool, ∑ x1 : Bool, ∑ x2 : Bool,
            (if x0 then pr 0 else 1 - pr 0) * (if x1 then pr 1 else 1 - pr 1) * (if x2 then pr 2 else 1 - pr 2) * (fA x2 * fB x0 x1) =
            ((1 - pr 2) * fA false + pr 2 * fA true) *
            ((1 - pr 0) * (1 - pr 1) * fB false false + (1 - pr 0) * pr 1 * fB false true + pr 0 * (1 - pr 1) * fB true false + pr 0 * pr 1 * fB true true) := by
          simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]; ring
        have eT : ∑ x0 : Bool, ∑ x1 : Bool, ∑ x2 : Bool,
            (if x0 then pr 0 else 1 - pr 0) * (if x1 then pr 1 else 1 - pr 1) * (if x2 then pr 2 else 1 - pr 2) * ((1 - fA x2) * (1 - fB x0 x1)) =
            (1 - ((1 - pr 2) * fA false + pr 2 * fA true)) *
            (1 - ((1 - pr 0) * (1 - pr 1) * fB false false + (1 - pr 0) * pr 1 * fB false true + pr 0 * (1 - pr 1) * fB true false + pr 0 * pr 1 * fB true true)) := by
          simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]; ring
        rw [eH] at hstepH; rw [eT] at hstepT
        have hbd := hpair_bd (pr 2) (pr 0) (pr 1) (hpr 2) (hpr 0) (hpr 1)
        exact (mul_le_mul hstepH hstepT hT_nn (hH_nn.trans hstepH)).trans hbd
    have hbit (u : Bool) : 0 ≤ (if u then (1 : ℝ) else 0) ∧ (if u then (1 : ℝ) else 0) ≤ 1 := by cases u <;> norm_num
    obtain ⟨i, hi⟩ := hdeg
    fin_cases i <;> rcases hi with hi | hi
    · -- g 0 ignores x2 → g 0 uses x0, g 2 uses (x1, x2)
      refine hsplit_1_2 0 (fun x0 => if g 0 false x0 then 1 else 0) (fun x1 x2 => if g 2 x1 x2 then 1 else 0)
        (fun x => hbit _) (fun x y => hbit _)
        (fun x0 x1 x2 => by have : g 0 x2 x0 = g 0 false x0 := by cases x2 with | false => rfl | true => exact (hi x0).symm
                            rw [this]; cases g 0 false x0 <;> cases g 1 x0 x1 <;> cases g 2 x1 x2 <;> norm_num)
        (fun x0 x1 x2 => by have : g 0 x2 x0 = g 0 false x0 := by cases x2 with | false => rfl | true => exact (hi x0).symm
                            rw [this]; cases g 0 false x0 <;> cases g 1 x0 x1 <;> cases g 2 x1 x2 <;> norm_num)
    · -- g 0 ignores x0 → g 0 uses x2, g 1 uses (x0, x1)
      refine hsplit_1_2 2 (fun x2 => if g 0 x2 false then 1 else 0) (fun x0 x1 => if g 1 x0 x1 then 1 else 0)
        (fun x => hbit _) (fun x y => hbit _)
        (fun x0 x1 x2 => by have : g 0 x2 x0 = g 0 x2 false := by cases x0 with | false => rfl | true => exact (hi x2).symm
                            rw [this]; cases g 0 x2 false <;> cases g 1 x0 x1 <;> cases g 2 x1 x2 <;> norm_num)
        (fun x0 x1 x2 => by have : g 0 x2 x0 = g 0 x2 false := by cases x0 with | false => rfl | true => exact (hi x2).symm
                            rw [this]; cases g 0 x2 false <;> cases g 1 x0 x1 <;> cases g 2 x1 x2 <;> norm_num)
    · -- g 1 ignores x0 → g 1 uses x1, g 0 uses (x0, x2)
      refine hsplit_1_2 1 (fun x1 => if g 1 false x1 then 1 else 0) (fun x0 x2 => if g 0 x2 x0 then 1 else 0)
        (fun x => hbit _) (fun x y => hbit _)
        (fun x0 x1 x2 => by have : g 1 x0 x1 = g 1 false x1 := by cases x0 with | false => rfl | true => exact (hi x1).symm
                            rw [this]; cases g 0 x2 x0 <;> cases g 1 false x1 <;> cases g 2 x1 x2 <;> norm_num)
        (fun x0 x1 x2 => by have : g 1 x0 x1 = g 1 false x1 := by cases x0 with | false => rfl | true => exact (hi x1).symm
                            rw [this]; cases g 0 x2 x0 <;> cases g 1 false x1 <;> cases g 2 x1 x2 <;> norm_num)
    · -- g 1 ignores x1 → g 1 uses x0, g 2 uses (x1, x2)
      refine hsplit_1_2 0 (fun x0 => if g 1 x0 false then 1 else 0) (fun x1 x2 => if g 2 x1 x2 then 1 else 0)
        (fun x => hbit _) (fun x y => hbit _)
        (fun x0 x1 x2 => by have : g 1 x0 x1 = g 1 x0 false := by cases x1 with | false => rfl | true => exact (hi x0).symm
                            rw [this]; cases g 0 x2 x0 <;> cases g 1 x0 false <;> cases g 2 x1 x2 <;> norm_num)
        (fun x0 x1 x2 => by have : g 1 x0 x1 = g 1 x0 false := by cases x1 with | false => rfl | true => exact (hi x0).symm
                            rw [this]; cases g 0 x2 x0 <;> cases g 1 x0 false <;> cases g 2 x1 x2 <;> norm_num)
    · -- g 2 ignores x1 → g 2 uses x2, g 1 uses (x0, x1)
      refine hsplit_1_2 2 (fun x2 => if g 2 false x2 then 1 else 0) (fun x0 x1 => if g 1 x0 x1 then 1 else 0)
        (fun x => hbit _) (fun x y => hbit _)
        (fun x0 x1 x2 => by have : g 2 x1 x2 = g 2 false x2 := by cases x1 with | false => rfl | true => exact (hi x2).symm
                            rw [this]; cases g 0 x2 x0 <;> cases g 1 x0 x1 <;> cases g 2 false x2 <;> norm_num)
        (fun x0 x1 x2 => by have : g 2 x1 x2 = g 2 false x2 := by cases x1 with | false => rfl | true => exact (hi x2).symm
                            rw [this]; cases g 0 x2 x0 <;> cases g 1 x0 x1 <;> cases g 2 false x2 <;> norm_num)
    · -- g 2 ignores x2 → g 2 uses x1, g 0 uses (x0, x2)
      refine hsplit_1_2 1 (fun x1 => if g 2 x1 false then 1 else 0) (fun x0 x2 => if g 0 x2 x0 then 1 else 0)
        (fun x => hbit _) (fun x y => hbit _)
        (fun x0 x1 x2 => by have : g 2 x1 x2 = g 2 x1 false := by cases x2 with | false => rfl | true => exact (hi x1).symm
                            rw [this]; cases g 0 x2 x0 <;> cases g 1 x0 x1 <;> cases g 2 x1 false <;> norm_num)
        (fun x0 x1 x2 => by have : g 2 x1 x2 = g 2 x1 false := by cases x2 with | false => rfl | true => exact (hi x1).symm
                            rw [this]; cases g 0 x2 x0 <;> cases g 1 x0 x1 <;> cases g 2 x1 false <;> norm_num)
  -- Non-degenerate: all 3 gates are `AND` or `OR`!
  push Not at hdeg
  have ho_ex (i : Fin 3) : ∃ o : Bool, ∀ x y, g i x y = if o then x || y else x && y := by
    rcases mon2_eq_and_or (g i) (hg_mono i) (hdeg i).1 (hdeg i).2 with hA | hO
    · exact ⟨false, fun x y => by simp [hA]⟩
    · exact ⟨true, fun x y => by simp [hO]⟩
  choose o ho using ho_ex
  have hAAA_le (x0 x1 x2 : ℝ) (hx0 : x0 ∈ Set.Icc (0 : ℝ) 1) (hx1 : x1 ∈ Set.Icc (0 : ℝ) 1)
      (hx2 : x2 ∈ Set.Icc (0 : ℝ) 1) (hH : headPoly q3 t3 ≤ x0 * x1 * x2) (hT : tailPoly q3 t3 ≤ triT x0 x1 x2) :
      min (headPoly p t) (tailPoly p t) ≤ w := by
    have h1 := min_le_min (mul_le_mul_of_nonneg_left hH (sq_nonneg (b : ℝ)))
      (mul_le_mul_of_nonneg_left hT (sq_nonneg (1 - (b : ℝ))))
    have h2 : min ((b : ℝ) ^ 2 * (x0 * x1 * x2)) ((1 - (b : ℝ)) ^ 2 * triT x0 x1 x2) ≤ w := by
      have := wgm_dom_floorPay_le (m := 2) (k := 1) rfl (by decide) hw (b := b)
        (H := (b : ℝ) * (x0 * x1 * x2)) (T := (1 - (b : ℝ)) * triT x0 x1 x2)
        (mul_nonneg b.property.1 (mul_nonneg (mul_nonneg hx0.1 hx1.1) hx2.1))
        (mul_nonneg (sub_nonneg.mpr b.property.2) (triT_nonneg hx0 hx1 hx2))
        b.property hx0 hx1 hx2 le_rfl le_rfl
      convert this using 1 <;> ring
    exact (min_le_min hH_tot hT_tot).trans (h1.trans h2)
  have hOOO_le (x0 x1 x2 : ℝ) (hx0 : x0 ∈ Set.Icc (0 : ℝ) 1) (hx1 : x1 ∈ Set.Icc (0 : ℝ) 1)
      (hx2 : x2 ∈ Set.Icc (0 : ℝ) 1) (hH : headPoly q3 t3 ≤ triT x0 x1 x2) (hT : tailPoly q3 t3 ≤ x0 * x1 * x2) :
      min (headPoly p t) (tailPoly p t) ≤ w := by
    let b' : I := ⟨1 - (b : ℝ), sub_nonneg.mpr b.property.2, sub_le_self _ b.property.1⟩
    have h1 := min_le_min (mul_le_mul_of_nonneg_left hH (sq_nonneg (b : ℝ)))
      (mul_le_mul_of_nonneg_left hT (sq_nonneg (1 - (b : ℝ))))
    have h2 : min ((b' : ℝ) ^ 2 * (x0 * x1 * x2)) ((1 - (b' : ℝ)) ^ 2 * triT x0 x1 x2) ≤ w := by
      have := wgm_dom_floorPay_le (m := 2) (k := 1) rfl (by decide) hw (b := b')
        (H := (b' : ℝ) * (x0 * x1 * x2)) (T := (1 - (b' : ℝ)) * triT x0 x1 x2)
        (mul_nonneg b'.property.1 (mul_nonneg (mul_nonneg hx0.1 hx1.1) hx2.1))
        (mul_nonneg (sub_nonneg.mpr b'.property.2) (triT_nonneg hx0 hx1 hx2))
        b'.property hx0 hx1 hx2 le_rfl le_rfl
      convert this using 1 <;> ring
    have hrew : min ((b' : ℝ) ^ 2 * (x0 * x1 * x2)) ((1 - (b' : ℝ)) ^ 2 * triT x0 x1 x2) =
        min ((b : ℝ) ^ 2 * triT x0 x1 x2) ((1 - (b : ℝ)) ^ 2 * (x0 * x1 * x2)) := by
      dsimp only [b']; rw [show (1 : ℝ) - (1 - (b : ℝ)) = (b : ℝ) by ring, min_comm]
    rw [hrew] at h2
    exact (min_le_min hH_tot hT_tot).trans (h1.trans h2)
  have hAAO_16 (x y z : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
      (x * y * z) * ((1 - x) * (1 - y)) ≤ 1 / 16 := by
    have m1 := mul_le_mul (pq_le_quarter (x := x)) (pq_le_quarter (x := y))
      (mul_nonneg hy.1 (sub_nonneg.mpr hy.2)) (by norm_num)
    have m2 := mul_le_mul m1 hz.2 hz.1 (by norm_num)
    linarith only [m2]
  have hqpr (i : Fin 3) : 1 - pr i ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (hpr i).2, sub_le_self _ (hpr i).1⟩
  cases ho0 : o 0 <;> cases ho1 : o 1 <;> cases ho2 : o 2
  · refine hAAA_le (pr 0) (pr 1) (pr 2) (hpr 0) (hpr 1) (hpr 2) ?_ ?_
    · rw [hH3_eq]; simp only [ho, ho0, ho1, ho2, Fintype.sum_bool, Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]; exact le_of_eq (by ring)
    · rw [hT3_eq]; unfold triT; simp only [ho, ho0, ho1, ho2, Fintype.sum_bool, Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]; exact le_of_eq (by ring)
  · apply hkill_16; rw [hH3_eq, hT3_eq]; simp only [ho, ho0, ho1, ho2, Fintype.sum_bool, Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false, Bool.not_true, Bool.not_false, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
    refine le_trans (le_of_eq ?_) (by simpa only [one_div] using hAAO_16 (pr 1) (pr 2) (pr 0) (hpr 1) (hpr 2) (hpr 0)); ring
  · apply hkill_16; rw [hH3_eq, hT3_eq]; simp only [ho, ho0, ho1, ho2, Fintype.sum_bool, Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false, Bool.not_true, Bool.not_false, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
    refine le_trans (le_of_eq ?_) (by simpa only [one_div] using hAAO_16 (pr 0) (pr 1) (pr 2) (hpr 0) (hpr 1) (hpr 2)); ring
  · apply hkill_16; rw [hH3_eq, hT3_eq]; simp only [ho, ho0, ho1, ho2, Fintype.sum_bool, Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false, Bool.not_true, Bool.not_false, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
    refine le_trans (le_of_eq ?_) (by simpa only [one_div] using hAAO_16 (1 - pr 0) (1 - pr 2) (1 - pr 1) (hqpr 0) (hqpr 2) (hqpr 1)); ring
  · apply hkill_16; rw [hH3_eq, hT3_eq]; simp only [ho, ho0, ho1, ho2, Fintype.sum_bool, Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false, Bool.not_true, Bool.not_false, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
    refine le_trans (le_of_eq ?_) (by simpa only [one_div] using hAAO_16 (pr 0) (pr 2) (pr 1) (hpr 0) (hpr 2) (hpr 1)); ring
  · apply hkill_16; rw [hH3_eq, hT3_eq]; simp only [ho, ho0, ho1, ho2, Fintype.sum_bool, Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false, Bool.not_true, Bool.not_false, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
    refine le_trans (le_of_eq ?_) (by simpa only [one_div] using hAAO_16 (1 - pr 0) (1 - pr 1) (1 - pr 2) (hqpr 0) (hqpr 1) (hqpr 2)); ring
  · apply hkill_16; rw [hH3_eq, hT3_eq]; simp only [ho, ho0, ho1, ho2, Fintype.sum_bool, Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false, Bool.not_true, Bool.not_false, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
    refine le_trans (le_of_eq ?_) (by simpa only [one_div] using hAAO_16 (1 - pr 1) (1 - pr 2) (1 - pr 0) (hqpr 1) (hqpr 2) (hqpr 0)); ring
  · refine hOOO_le (1 - pr 0) (1 - pr 1) (1 - pr 2) (hqpr 0) (hqpr 1) (hqpr 2) ?_ ?_
    · rw [hH3_eq]; unfold triT; simp only [ho, ho0, ho1, ho2, Fintype.sum_bool, Bool.false_eq_true, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]; exact le_of_eq (by ring)
    · rw [hT3_eq]; simp only [ho, ho0, ho1, ho2, Fintype.sum_bool, Bool.false_eq_true, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]; exact le_of_eq (by ring)

/-! ## 7. Main 7-player consequences -/

/-- **Seven-player global edge-count breakthrough**: every strict counterexample to
`value 7 = max groupPairsValues 2` is Hall-free and has **at least 8 live edges**! -/
theorem seven_counter_edges_ge_eight {p : Seven.Bias} {t : Seven.Tab} {w : ℝ}
    (ht : Seven.Least p t (value 7) w)
    (hnot : ¬ IsGreatest (groupPairsValues 2) (value 7)) :
    HallFree p Finset.univ ∧ 8 ≤ (live p).card := by
  obtain ⟨wc, hwc, _, _⟩ := Seven.threshold_interval
  have hgt : wc < value 7 := (Seven.seven_lower hwc.1).lt_of_ne fun heq => hnot (heq ▸ hwc)
  have hmin : wc < min (headPoly p t) (tailPoly p t) := by
    rw [ht.balancedH, ht.balancedT, min_self]; exact hgt
  obtain ⟨hh, hp7⟩ := seven_counter_edges_ge_seven ht hnot
  refine ⟨hh, ?_⟩
  by_contra! hlt
  have he7 : (live p).card = 7 := by omega
  have hfp : floorPay p t Finset.univ 0 0 = min (headPoly p t) (tailPoly p t) := by
    simp [floorPay, col, unanimous, headPoly, tailPoly, avg, face]
  have hmin2 : ∀ i : Fin 7, 2 ≤ (adjSet p Finset.univ i).card := by
    by_contra! hnot2
    obtain ⟨a, ha_lt⟩ := hnot2
    have ha_pos := hh.deg_pos (Finset.mem_univ a)
    have ha_deg1 : (adjSet p Finset.univ a).card = 1 := by omega
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp ha_deg1
    have hb_mem : b ∈ adjSet p Finset.univ a := by rw [hb_eq]; simp
    obtain ⟨_, hab⟩ := mem_adjSet.mp hb_mem
    obtain ⟨u, hu⟩ := leaf_peel (k := 0) p t (Finset.mem_univ a) (Finset.mem_univ b) hab.ne hb_eq 0
    let S := (Finset.univ : Finset (Fin 7)) \ {a, b}
    have hS5 : S.card = 5 := by
      have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({a, b} : Finset (Fin 7)))
      rw [Finset.card_pair hab.ne] at hc; simp at hc; omega
    have hu_gt : wc < floorPay p t S 1 u := (hfp.symm ▸ hmin).trans_le hu
    have h7S := (five_liveIn_ge_seven (n := 7) (k := 1) (by decide) (by decide)
      p t (by omega) hS5 u hwc hu_gt).2.2
    obtain ⟨d1, hd1_live, ha1, _, _⟩ := hab
    have hnot1 : d1 ∉ liveIn p S := fun h =>
      (Finset.mem_sdiff.mp ((Finset.mem_filter.mp h).2 ha1)).2 (by simp)
    have hsub : insert d1 (liveIn p S) ⊆ live p :=
      Finset.insert_subset hd1_live (Finset.filter_subset _ _)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot1] at hc
    omega
  have hhand := sum_deg_eq_two_edges p Finset.univ
  have heq_in : liveIn p Finset.univ = live p := by ext d; simp [liveIn]
  rw [heq_in, he7] at hhand
  have hdeg2 : ∀ i : Fin 7, (adjSet p Finset.univ i).card = 2 := by
    intro i; by_contra hne
    have hlt' : 2 < (adjSet p Finset.univ i).card := lt_of_le_of_ne (hmin2 i) (Ne.symm hne)
    have hgt' := Finset.sum_lt_sum (fun j _ => hmin2 j) ⟨i, Finset.mem_univ i, hlt'⟩
    simp at hgt'; omega
  rcases seven_eq_seven_classify p hdeg2 with hc7 | hc34
  · exact (c7_floorPay_lt p t hc7 hwc).not_gt hmin
  · exact (c3c4_floorPay_le p t hc34 hwc).not_gt hmin

/-- **Tightened seven-player `5+2` window**:
any `5+2` strategy reaching `value 7` forces `8 ≤ |live p| ≤ 11`, `7 ≤ |shared d u| ≤ 10`,
`|live p| ≤ |shared d u| + 1`, `HallFree u d.valᶜ`, and `min deg ≥ 2` inside `d.valᶜ`. -/
theorem seven_five_pair_window_seven {p u : Seven.Bias} {t g : Seven.Tab} {w : ℝ} {d : Seven.Axis}
    (ht : Seven.Least p t (value 7) w)
    (hnot : ¬ IsGreatest (groupPairsValues 2) (value 7))
    (a : I) (hge : value 7 ≤ floorPay u g d.valᶜ 1 a) :
    8 ≤ (live p).card ∧ (live p).card ≤ 11 ∧
    7 ≤ (Seven.StrictPair.shared d u).card ∧ (Seven.StrictPair.shared d u).card ≤ 10 ∧
    (live p).card ≤ (Seven.StrictPair.shared d u).card + 1 ∧
    HallFree u d.valᶜ ∧
    (∀ i ∈ d.valᶜ, 2 ≤ (adjSet u d.valᶜ i).card) := by
  obtain ⟨_, hp8⟩ := seven_counter_edges_ge_eight ht hnot
  obtain ⟨wc, hwc, _, _⟩ := Seven.threshold_interval
  have hwc_lt : wc < floorPay u g d.valᶜ 1 a :=
    ((Seven.seven_lower hwc.1).lt_of_ne fun heq => hnot (heq ▸ hwc)).trans_le hge
  obtain ⟨hh, hdeg, hlive7⟩ := five_liveIn_ge_seven (n := 7) (k := 1) (by decide) (by decide)
    u g (by rw [Seven.StrictPair.five d]) (Seven.StrictPair.five d) a hwc hwc_lt
  have hsh_eq : liveIn u d.valᶜ = Seven.StrictPair.shared d u := by
    ext e; simp [liveIn, Seven.StrictPair.shared, Seven.internal, and_comm]
  rw [hsh_eq] at hlive7
  have hsh_le : (Seven.StrictPair.shared d u).card ≤ 10 :=
    (Finset.card_le_card Finset.inter_subset_left).trans (Seven.StrictPair.ten d)
  have hsz : (live p).card ≤ (Seven.StrictPair.shared d u).card + 1 := by
    by_contra! hlt
    exact (Seven.StrictPair.strict_size ht hlt g a).not_ge hge
  exact ⟨hp8, by omega, hlive7, hsh_le, hsz, hh, hdeg⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.SixEdge
