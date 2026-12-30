import PetalBounds

/-!
# A four-point shattering obstruction for the ten-point case

Each exceptional point has to occur with a point of the core. Otherwise
it varies against all five petals off the core. Two exchange families
supply all the intermediate trace patterns on one common petal.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {T Z W : Finset α} {x y t i z : α}

theorem toggle_exchange (hac : IsAC F)
    (h1 : i ∈ varying ((twins x y F).memberSubfamily t))
    (h0 : i ∈ varying ((twins x y F).nonMemberSubfamily t))
    (hix : i ≠ x) (hiy : i ≠ y) (hit : i ≠ t) (hxt : x ≠ t) (hyt : y ≠ t)
    (p q b : Prop) :
    ∃ A ∈ F, (x ∈ A ↔ p) ∧ (y ∈ A ↔ ¬ p) ∧ (t ∈ A ↔ q) ∧ (i ∈ A ↔ b) := by
  have hh : ∃ R ∈ twins x y F, (t ∈ R ↔ q) ∧ (i ∈ R ↔ b) := by
    by_cases hq : q
    · obtain ⟨R,hr,hb⟩ := varying_value h1 b
      exact ⟨_,(mem_memberSubfamily.mp hr).1,iff_of_true (mem_insert_self _ _) hq,
        by simpa only [mem_insert,hit,false_or] using hb⟩
    obtain ⟨R,hr,hb⟩ := varying_value h0 b
    exact ⟨R,(mem_nonMemberSubfamily.mp hr).1,iff_of_false (mem_nonMemberSubfamily.mp hr).2 hq,hb⟩
  obtain ⟨R,hr,ht,hi⟩ := hh
  obtain ⟨hx,hy,hX,hY,hxy⟩ := (twins_iff hac).mp hr
  by_cases hp : p
  · exact ⟨_,hX,iff_of_true (mem_insert_self _ _) hp,
      iff_of_false (by simp [hxy.symm,hy]) (not_not.mpr hp),
      by simpa only [mem_insert,hxt.symm,false_or] using ht,
      by simpa only [mem_insert,hix,false_or] using hi⟩
  exact ⟨_,hY,iff_of_false (by simp [hxy,hx]) hp,iff_of_true (mem_insert_self _ _) hp,
    by simpa only [mem_insert,hyt.symm,false_or] using ht,
    by simpa only [mem_insert,hiy,false_or] using hi⟩

theorem alternate_four (hxy : x ≠ y) (hxt : x ≠ t) (hyt : y ≠ t)
    (hix : i ≠ x) (hiy : i ≠ y) (hit : i ≠ t)
    (hv : F.vcDim ≤ 3)
    (hpair : ∀ p q b : Prop, ∃ A ∈ F,
      (x ∈ A ↔ p) ∧ (y ∈ A ↔ ¬ p) ∧ (t ∈ A ↔ q) ∧ (i ∈ A ↔ b))
    (hpair' : ∀ p q b : Prop, ∃ A ∈ F,
      (x ∈ A ↔ p) ∧ (t ∈ A ↔ ¬ p) ∧ (y ∈ A ↔ q) ∧ (i ∈ A ↔ b))
    (hall : ∀ b : Prop, ∃ A ∈ F, x ∈ A ∧ y ∈ A ∧ t ∈ A ∧ (i ∈ A ↔ b))
    (hzero : ∀ b : Prop, ∃ A ∈ F, x ∉ A ∧ y ∉ A ∧ t ∉ A ∧ (i ∈ A ↔ b)) : False := by
  have all (p q r b : Prop) : ∃ A ∈ F,
      (x ∈ A ↔ p) ∧ (y ∈ A ↔ q) ∧ (t ∈ A ↔ r) ∧ (i ∈ A ↔ b) := by
    by_cases hpq : q ↔ ¬ p
    · obtain ⟨A,ha,hx,hy,ht,hi⟩ := hpair p r b
      exact ⟨A,ha,hx,hy.trans hpq.symm,ht,hi⟩
    by_cases hpr : r ↔ ¬ p
    · obtain ⟨A,ha,hx,ht,hy,hi⟩ := hpair' p q b
      exact ⟨A,ha,hx,hy,ht.trans hpr.symm,hi⟩
    by_cases hp : p
    · obtain ⟨A,ha,hx,hy,ht,hi⟩ := hall b
      exact ⟨A,ha,iff_of_true hx hp,iff_of_true hy (by tauto),iff_of_true ht (by tauto),hi⟩
    obtain ⟨A,ha,hx,hy,ht,hi⟩ := hzero b
    exact ⟨A,ha,iff_of_false hx hp,iff_of_false hy (by tauto),iff_of_false ht (by tauto),hi⟩
  have hsh : F.Shatters {i,x,y,t} := by
    intro S hs
    obtain ⟨A,ha,hx,hy,ht,hi⟩ := all (x ∈ S) (y ∈ S) (t ∈ S) (i ∈ S)
    refine ⟨A,ha,Subset.antisymm ?_ ?_⟩
    · intro j hj
      obtain ⟨hj',hjA⟩ := mem_inter.mp hj
      simp only [mem_insert,mem_singleton] at hj'
      rcases hj' with rfl | rfl | rfl | rfl
      · exact hi.mp hjA
      · exact hx.mp hjA
      · exact hy.mp hjA
      · exact ht.mp hjA
    intro j hj
    have hj' := hs hj
    refine mem_inter.mpr ⟨hj',?_⟩
    simp only [mem_insert,mem_singleton] at hj'
    rcases hj' with rfl | rfl | rfl | rfl
    · exact hi.mpr hj
    · exact hx.mpr hj
    · exact hy.mpr hj
    · exact ht.mpr hj
  have hh := hsh.card_le_vcDim.trans hv
  rw [card_insert_of_notMem (by simp [hix,hiy,hit]),
    card_insert_of_notMem (by simp [hxy,hxt]),card_pair hyt] at hh
  omega

variable [Fintype α]

theorem TenFan.off_core (h : TenFan F T Z W) :
    ∃ i ∈ W, ¬ ∀ b : Prop, ∃ A ∈ F, Disjoint T A ∧ (i ∈ A ↔ b) := by
  obtain ⟨x,y,t,hxy,hxt,hyt,hT⟩ := card_eq_three.mp (mem_shadow.mp h.core).1
  have hT' : T = {x,t,y} := by rw [hT,Finset.pair_comm y t]
  have h1 := h.exchange_variation hT hxy hxt hyt
  have h2 := h.exchange_variation hT' hxt hxy hyt.symm
  let A := W ∩ varying ((twins x y F).nonMemberSubfamily t)
  let B := W ∩ varying ((twins x t F).nonMemberSubfamily y)
  have hle : (A ∪ B).card ≤ 5 :=
    (card_le_card (union_subset inter_subset_left inter_subset_left)).trans h.five.le
  have hhi : 0 < (A ∩ B).card := by
    have := card_union_add_card_inter A B
    change 3 ≤ A.card at h1
    change 3 ≤ B.card at h2
    omega
  obtain ⟨i,hi⟩ := card_pos.mp hhi
  obtain ⟨ha,hb⟩ := mem_inter.mp hi
  obtain ⟨hiW,hva⟩ := mem_inter.mp ha
  have hvb := (mem_inter.mp hb).2
  have hn := (h.in_ordinary.mp hiW).2.1
  rw [hT] at hn
  simp only [mem_insert,mem_singleton,not_or] at hn
  have hix : i ≠ x := hn.1
  have hiy : i ≠ y := hn.2.1
  have hit : i ≠ t := hn.2.2
  refine ⟨i,hiW,fun hz => alternate_four hxy hxt hyt hix hiy hit h.fails.vc
    (toggle_exchange h.fails.ac ((h.spokes hT hxy hxt hyt).varies_on hiW) hva
      hix hiy hit hxt hyt)
    (toggle_exchange h.fails.ac ((h.spokes hT' hxt hxy hyt.symm).varies_on hiW) hvb
      hix hit hiy hxy hyt.symm) ?_ ?_⟩
  · intro b
    have aux : ∃ j ∈ W, i = j ↔ b := by
      by_cases hbb : b
      · exact ⟨i,hiW,iff_of_true rfl hbb⟩
      obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (W.erase i).card by
        have := card_erase_add_one hiW;have := h.five;omega)
      exact ⟨j,(mem_erase.mp hj).2,iff_of_false (mem_erase.mp hj).1.symm hbb⟩
    obtain ⟨j,hj,hij⟩ := aux
    exact ⟨_,h.petals j hj,by simp [hT],by simp [hT],by simp [hT],
      by simpa only [mem_insert,(h.in_ordinary.mp hiW).2.1,or_false] using hij⟩
  intro b
  obtain ⟨R,hr,hd,hiR⟩ := hz b
  exact ⟨R,hr,disjoint_left.mp hd (by simp [hT]),disjoint_left.mp hd (by simp [hT]),
    disjoint_left.mp hd (by simp [hT]),hiR⟩

theorem TenFan.meets_core (h : TenFan F T Z W) (hz : z ∈ Z) :
    ∃ t ∈ T, t ∈ nbr z F := by
  by_contra! hn
  obtain ⟨i,hi,hi'⟩ := h.off_core
  have hzT : z ∉ T := fun hh => disjoint_left.mp h.disj hh hz
  have hzW : z ∉ W := fun hh => (h.in_ordinary.mp hh).2.2 hz
  have hne : (F.nonMemberSubfamily z).Nonempty :=
    ⟨_,mem_nonMemberSubfamily.mpr ⟨h.petals i hi,by
      simp [hzT,show z ≠ i from fun e => hzW (e.symm ▸ hi)]⟩⟩
  have hs : nbr z F ⊆ Z.erase z ∪ W := by
    intro j hj
    have hjT : j ∉ T := fun hh => hn j hh hj
    by_cases hjZ : j ∈ Z
    · exact mem_union_left _ (mem_erase.mpr ⟨(mem_nbr.mp hj).1,hjZ⟩)
    exact mem_union_right _ (h.in_ordinary.mpr ⟨(mem_filter.mp hj).1,hjT,hjZ⟩)
  have hc := (card_union_le (Z.erase z) W).trans (show (Z.erase z).card+W.card ≤ 6 by
    have := card_erase_add_one hz;have := h.two;have := h.five;omega)
  have he := (tight_narrow_point h.tight h.fails.ac h.fails.large (h.holes hz) hne hs hc).2
  have hv : i ∈ varying (F.memberSubfamily z) := he.symm ▸ mem_union_right _ hi
  apply hi'
  intro b
  obtain ⟨A,ha,hia⟩ := varying_value hv b
  have hf := (mem_memberSubfamily.mp ha).1
  refine ⟨_,hf,disjoint_left.mpr ?_,by
    simpa only [mem_insert,show i ≠ z from fun e => hzW (e ▸ hi),false_or] using hia⟩
  exact fun t ht htA => hn t ht (mem_nbr.mpr
    ⟨fun e => hzT (e ▸ ht),_,hf,mem_insert_self _ _,htA⟩)

end VCShadow.Sections
#print axioms VCShadow.Sections.TenFan.off_core
#print axioms VCShadow.Sections.TenFan.meets_core
