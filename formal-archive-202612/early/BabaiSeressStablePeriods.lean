import BabaiSeressOrbitQuotients
import BabaiSeressBlockDiameter

/-! # Combining separate period layers preserved by a second short word -/

namespace BabaiSeressStablePeriods

open Finset Equiv Equiv.Perm Function BabaiSeressDiameterTransfer BabaiSeressFivePointAction
  BabaiSeressMarkedKernels BabaiSeressConjectures
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem full_mark_of_orders (J : Subgroup Mark) (a b : J)
    (three : orderOf a=3) (five : orderOf b=5) : J=⊤ := by
  have simple : IsSimpleGroup Mark := alternatingGroup.isSimpleGroup (α := Fin 5) (by simp)
  have total : Nat.card Mark=60 := by
    rw [Nat.card_eq_fintype_card,card_alternatingGroup,Fintype.card_fin]; decide
  have da := orderOf_dvd_natCard a
  have db := orderOf_dvd_natCard b
  rw [three] at da; rw [five] at db
  have low := Nat.le_of_dvd (Nat.card_pos (α := J)) ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd da db)
  have eq := J.card_mul_index
  rw [total] at eq
  have bound : J.index≤4 := by nlinarith only [eq,Nat.mul_le_mul_right J.index low]
  rcases J.normalCore_normal.eq_bot_or_eq_top with core|core
  · have dvd : J.normalCore.index ∣ J.index.factorial := by
      rw [Subgroup.normalCore_eq_ker,Subgroup.index_ker,Subgroup.index_eq_card,← Nat.card_perm]
      exact Subgroup.card_subgroup_dvd_card _
    rw [core,Subgroup.index_bot,total] at dvd
    have := Nat.le_of_dvd (Nat.factorial_pos _) dvd
    have cap := Nat.factorial_le bound
    norm_num at cap; omega
  · exact top_unique (core ▸ J.normalCore_le)

/-- A three-cycle and its conjugate can be chosen so that their product is a
five-cycle. This implements generation on the marks using one shift. -/
private def first : Mark := ⟨swap 0 1*swap 1 2,by
  rw [mem_alternatingGroup,map_mul,sign_swap (by decide : (0:Fin 5)≠1),sign_swap (by decide : (1:Fin 5)≠2)]; decide⟩

private def shift : Mark := ⟨finRotate 5^2,by
  rw [mem_alternatingGroup,map_pow]
  rcases Int.units_eq_one_or (sign (finRotate 5)) with hh|hh <;> rw [hh] <;> decide⟩

private theorem labels_generate (a b : Mark) (ao : orderOf a=3) (co : orderOf (a*(b*a*b⁻¹))=5) :
    Subgroup.closure ({a,b*a*b⁻¹} : Set Mark)=⊤ := by
  let c := b*a*b⁻¹
  let J := Subgroup.closure ({a,c} : Set Mark)
  have am : a∈J := Subgroup.subset_closure (by simp)
  have cm : c∈J := Subgroup.subset_closure (by simp)
  apply full_mark_of_orders J ⟨a,am⟩ ⟨a*c,J.mul_mem am cm⟩
  · exact (Subgroup.orderOf_coe (⟨a,am⟩ : J)).symm.trans ao
  · exact (Subgroup.orderOf_coe (⟨a*c,J.mul_mem am cm⟩ : J)).symm.trans co

set_option maxRecDepth 4096 in
theorem three_cycle_marks :
    ∃ a b : Mark, orderOf a=3 ∧ Subgroup.closure ({a,b*a*b⁻¹} : Set Mark)=⊤ := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ao : orderOf first=3 := orderOf_eq_prime (by apply Subtype.ext; ext1 i; fin_cases i <;> rfl)
    (fun eq => (by decide : (1:Fin 5)≠0) (congrArg (fun z : Mark => z.val 0) eq))
  let c := shift*first*shift⁻¹
  have orbit (i : Fin 5) : (first*c).val i=finRotate 5 i := by fin_cases i <;> rfl
  have rot : (first*c).val=finRotate 5 := Equiv.ext orbit
  have co : orderOf (first*c)=5 := orderOf_eq_prime (by
    apply Subtype.ext; change (first*c).val^5=1
    rw [rot]; decide)
    (fun eq => (by decide : (1:Fin 5)≠0) (congrArg (fun z : Mark => z.val 0) eq))
  exact ⟨first,shift,ao,labels_generate first shift ao co⟩

/-- Two short words suffice. Only the second word needs to be tested for
preservation of each selected period layer of the first. Different layers may
have unrelated periods. -/
theorem seed_of_stable_periods (v : Fin 5 ↪ X) (d h : marked v) {S : Set (Alt X)} {K R : ℕ}
    (dc : Short S K (action v d)) (hc : Short S K (action v h))
    (gen : Subgroup.closure ({label v d,label v h} : Set Mark)=⊤)
    (r : X → ℕ) (Q : Finset ℕ) (some : Q.Nonempty)
    (legit : ∀ q ∈ Q, q≤R ∧ ¬orderOf (label v d) ∣ q)
    (onD : ∀ x, r ((action v d).val x)=r x)
    (period : ∀ x, r x∈Q → minimalPeriod ((action v d).val : X → X) x ∣ r x)
    (stable : ∀ q ∈ Q, ∀ x, r ((action v h).val x)=q ↔ r x=q)
    (covered : 4*(univ.filter (fun x => r x∉Q)).card≤Fintype.card X) :
    ∃ z : Alt X, z≠1 ∧ Short S (4*Q.card^2*(K*R+2*(K*Fintype.card Mark))) z ∧
      4*z.val.support.card≤Fintype.card X := by
  classical
  let T : Set (marked v) := {d,h}
  let J := Subgroup.closure T
  let act := (action v).comp J.subtype
  let mark := (label v).comp J.subtype
  have onto : mark.range=⊤ := by
    rw [show mark=(label v).comp J.subtype from rfl,MonoidHom.range_comp,Subgroup.range_subtype,
      show J=Subgroup.closure T from rfl,MonoidHom.map_closure]
    simpa only [T,Set.image_insert_eq,Set.image_singleton] using gen
  have lifts (a : Mark) : ∃ w : J, mark w=a ∧ Short S (K*Fintype.card Mark) (act w) := by
    obtain ⟨w,hw⟩ := MonoidHom.range_eq_top.mp onto a
    let : MulAction J Mark := MulAction.compHom Mark mark
    obtain ⟨z,c,hit⟩ := short_transporter (Subgroup.closure_preimage_eq_top T) (1 : Mark) w
    change mark z*1=mark w*1 at hit
    refine ⟨z,(by simpa using hit : mark z=mark w).trans hw,?_⟩
    apply BabaiSeressOrbitQuotients.map_short_word act _ c
    intro t ht
    change t.val=d ∨ t.val=h at ht
    change Short S K (action v t.val)
    rcases ht with e|e <;> rw [e] <;> assumption
  have keep (q : ℕ) (hq : q∈Q) (w : J) (x : X) : r ((act w).val x)=q ↔ r x=q := by
    have holds (s : marked v) (hs : s∈J) : ∀ y, r ((action v s).val y)=q ↔ r y=q := by
      induction hs using Subgroup.closure_induction with
      | mem s hs =>
        change s=d ∨ s=h at hs
        rcases hs with rfl|rfl
        · intro y; rw [onD]
        · exact stable q hq
      | one => intro y; simp
      | mul a b _ _ ha hb =>
        intro y; rw [map_mul,Subgroup.coe_mul,mul_apply,ha,hb]
      | inv a _ ha =>
        intro y; rw [map_inv,Subgroup.coe_inv]
        change r ((action v a).val.symm y)=q ↔ r y=q
        simpa only [Equiv.apply_symm_apply] using (ha ((action v a).val.symm y)).symm
    exact holds w.val w.2 x
  let index := (Fintype.equivFin (↥Q)).symm
  let e (i : Fin (Fintype.card Q)) := (index i).val
  let B (i : Fin (Fintype.card Q)) := univ.filter fun x => r x=e i
  let w : J := ⟨d,Subgroup.subset_closure (by simp [T])⟩
  have cover : 4*(univ.filter (fun x => ∀ i, x∉B i)).card ≤ Fintype.card X := by
    apply le_trans (Nat.mul_le_mul_left 4 (card_le_card ?_)) covered
    intro x hx; refine mem_filter.mpr ⟨mem_univ _,fun good => ?_⟩
    let j : Q := ⟨r x,good⟩
    apply (mem_filter.mp hx).2 (index.symm j)
    exact mem_filter.mpr ⟨mem_univ _,by simp [e,j]⟩
  have result := quarter_of_orbit_periods act mark (fun z eq => faithful_label v eq)
    (show 0<Fintype.card Q by simpa using card_pos.mpr some) lifts w dc B e
    (fun i => legit (e i) (index i).2) cover (fun i z x hx => by
      have eq := (keep _ (index i).2 z x).mpr (mem_filter.mp hx).2
      have member : r ((act z).val x)∈Q := eq.symm ▸ (index i).2
      have dv := period _ member
      change minimalPeriod ((action v d).val : X → X) ((act z).val x) ∣ e i
      rwa [eq] at dv)
  simpa only [Fintype.card_coe] using result

theorem diameter_of_stable_periods (D : ℕ) : ∃ C : ℕ, ∀ n : ℕ, 240≤n →
    ∀ S : Set (Alt (Fin n)), Subgroup.closure S=⊤ → ∀ v : Fin 5 ↪ Fin n,
    ∀ d h : marked v, Short S (n^D) (action v d) → Short S (n^D) (action v h) →
    Subgroup.closure ({label v d,label v h} : Set Mark)=⊤ →
    ∀ (r : Fin n → ℕ) (Q : Finset ℕ), Q.Nonempty → Q.card≤n → (∀ q ∈ Q, q≤n ∧ ¬orderOf (label v d) ∣ q) →
    (∀ x, r ((action v d).val x)=r x) →
    (∀ x, r x∈Q → minimalPeriod ((action v d).val : Fin n → Fin n) x ∣ r x) →
    (∀ q ∈ Q, ∀ x, r ((action v h).val x)=q ↔ r x=q) →
    4*(univ.filter (fun x => r x∉Q)).card≤n →
    (cayleyGraph S).diam≤n^C := by
  obtain ⟨C,finish⟩ := BabaiSeressBlockDiameter.uniform_seed_diameter.{0} (D+4)
  refine ⟨C,fun n large S gen v d h dc hc labels r Q some count legit onD period stable covered => ?_⟩
  obtain ⟨z,non,cost,small⟩ := seed_of_stable_periods v d h dc hc labels r Q some legit onD period stable
    (by simpa using covered)
  have size : Fintype.card Mark≤120 := by
    have le := Fintype.card_le_of_injective (alternatingGroup (Fin 5)).subtype Subtype.val_injective
    simpa only [Fintype.card_perm,Fintype.card_fin,show (5:ℕ).factorial=120 by decide] using le
  have le : 4*Q.card^2*(n^D*n+2*(n^D*Fintype.card Mark))≤n^(D+4) := calc
    _ ≤ 4*n^2*(n^D*n+2*(n^D*120)) := by gcongr
    _ ≤ n^D*(n^3*8) := by
      have t := Nat.mul_le_mul_left (n^D*n^2) large
      nlinarith only [t]
    _ ≤ n^D*(n^3*n) := by gcongr; omega
    _ = _ := by rw [pow_add]; ring
  simpa using (finish (Fin n) S gen (by simp; omega) z non
    (by simpa using short_mono le cost) (Or.inl small))

noncomputable def tailPeriod (v : Fin 5 ↪ X) (d : Perm X) (x : X) : ℕ :=
  if x∈univ.map v then 0 else minimalPeriod (d : X → X) x

/-- The inverse image of the period layer under `k` must be a union of
`d`-cycles. The word `k` itself may move between different period layers. -/
def useful (v : Fin 5 ↪ X) (d k : Perm X) (q : ℕ) : Prop :=
  ¬3∣q ∧ ∀ y, tailPeriod v d (k (d y))=q ↔ tailPeriod v d (k y)=q

theorem diameter_or_unstable_periods : ∃ C : ℕ, ∀ n : ℕ, 240≤n →
    ∀ S : Set (Alt (Fin n)), Subgroup.closure S=⊤ → ∀ v : Fin 5 ↪ Fin n,
    ∃ d k : marked v, Short S (n^5) (action v d) ∧ Short S (n^5) (action v k) ∧
      orderOf (label v d)=3 ∧ Subgroup.closure ({label v d,label v (k*d*k⁻¹)} : Set Mark)=⊤ ∧
      ((cayleyGraph S).diam≤n^C ∨ n<4*(univ.filter fun x : Fin n =>
        ¬useful v (action v d).val (action v k).val (tailPeriod v (action v d).val x)).card) := by
  classical
  obtain ⟨C,finish⟩ := diameter_of_stable_periods 6
  refine ⟨C,fun n large S gen v => ?_⟩
  obtain ⟨a,b,three,full⟩ := three_cycle_marks
  obtain ⟨d,da,dc⟩ := marked_lifts gen (v := v) (by simp; omega) a
  obtain ⟨k,kb,kc⟩ := marked_lifts gen (v := v) (by simp; omega) b
  simp only [Fintype.card_fin] at dc kc
  let h := k*d*k⁻¹
  have labels : Subgroup.closure ({label v d,label v h} : Set Mark)=⊤ := by
    simpa only [h,map_mul,map_inv,da,kb] using (show Subgroup.closure ({a,b*a*b⁻¹} : Set Mark)=⊤ from full)
  have ord : orderOf (label v d)=3 := da ▸ three
  refine ⟨d,k,dc,kc,ord,labels,?_⟩
  let f := (action v d).val
  let b' := (action v k).val
  let r := tailPeriod v f
  let Q := (univ.image r).filter (useful v f b')
  have mem (x : Fin n) : r x∈Q ↔ useful v f b' (r x) := by simp [Q]
  by_cases many : n<4*(univ.filter fun x => ¬useful v f b' (r x)).card
  · exact Or.inr many
  left
  have covered : 4*(univ.filter fun x => r x∉Q).card≤n := by simpa only [mem] using Nat.le_of_not_gt many
  have some : Q.Nonempty := by
    by_contra! empty
    have := covered; simp [empty] at this; omega
  have count : Q.card≤n := (card_filter_le ..).trans (card_image_le.trans (by simp))
  have dcost := short_mono (Nat.pow_le_pow_right (by omega : 0<n) (by decide : 5≤6)) dc
  have hcost : Short S (n^6) (action v h) := by
    change Short S _ ((action v) (k*d*k⁻¹))
    rw [map_mul,map_mul,map_inv]
    apply short_mono _ (short_mul (short_mul kc dc) (short_inv kc))
    rw [pow_succ' n 5]; exact (show n^5+n^5+n^5=3*n^5 by omega).le.trans (Nat.mul_le_mul_right _ (by omega))
  apply finish n large S gen v d h dcost hcost labels r Q some count
  · intro q hq
    obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_filter.mp hq).1
    exact ⟨by unfold r tailPeriod; split_ifs; exact Nat.zero_le _; simpa using (minimalPeriod_le_card (f := (f : Fin n → Fin n)) (x := x)),
      ord ▸ (mem_filter.mp hq).2.1⟩
  · intro x
    have stays : f x∈univ.map v ↔ x∈univ.map v := by
      constructor
      · intro hx; obtain ⟨i,_,ei⟩ := mem_map.mp hx
        refine mem_map.mpr ⟨(label v d).val.symm i,mem_univ _,f.injective ?_⟩
        rw [show f (v ((label v d).val.symm i))=v ((label v d).val ((label v d).val.symm i)) from d.property _,Equiv.apply_symm_apply,ei]
      · intro hx; obtain ⟨i,_,rfl⟩ := mem_map.mp hx
        exact mem_map.mpr ⟨(label v d).val i,mem_univ _,(d.property i).symm⟩
    change tailPeriod v f (f x)=tailPeriod v f x
    simp only [tailPeriod,stays]; split_ifs with hit
    · rfl
    · apply minimalPeriod_apply; exact ⟨orderOf f,orderOf_pos _,by
        change (f : Fin n → Fin n)^[orderOf f] x=x; rw [←Perm.coe_pow,pow_orderOf_eq_one]; rfl⟩
  · intro x _
    change minimalPeriod (f : Fin n → Fin n) x ∣ tailPeriod v f x
    unfold tailPeriod; split_ifs <;> simp
  · intro q hq x
    have rel := (mem_filter.mp hq).2.2 (b'.symm x)
    change r (b' (f (b'.symm x)))=q ↔ r x=q
    simpa only [Equiv.apply_symm_apply] using rel
  · exact covered

end BabaiSeressStablePeriods

#print axioms BabaiSeressStablePeriods.seed_of_stable_periods
#print axioms BabaiSeressStablePeriods.three_cycle_marks
#print axioms BabaiSeressStablePeriods.diameter_of_stable_periods
#print axioms BabaiSeressStablePeriods.diameter_or_unstable_periods
