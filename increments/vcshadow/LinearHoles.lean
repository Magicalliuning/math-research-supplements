import ConeDeficit

/-!
# The case in which each pair has exactly one missing third point

All graph conditions use the actual support. The two links on the
remaining points give two disjoint matchings of missing pairs.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {Q U : Finset α} {F : Finset (Finset α)}
    {x y z a b : α}

def Hole (F : Finset (Finset α)) (x y z : α) : Prop :=
  ¬ ∃ A ∈ F, x ∈ A ∧ y ∈ A ∧ z ∈ A

omit [DecidableEq α] in
theorem Hole.swap (h : Hole F x y z) : Hole F y x z :=
  fun ⟨A,ha,hy,hx,hz⟩ => h ⟨A,ha,hx,hy,hz⟩

omit [DecidableEq α] in
theorem Hole.end_swap (h : Hole F x y z) : Hole F x z y :=
  fun ⟨A,ha,hx,hz,hy⟩ => h ⟨A,ha,hx,hy,hz⟩

def MissingAtMostOne (F : Finset (Finset α)) (Q : Finset α) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ∀ z ∈ Q, z ≠ x → z ≠ y → Hole F x y z →
    ∀ w ∈ Q, w ≠ x → w ≠ y → Hole F x y w → z = w

def MissingOne (F : Finset (Finset α)) (Q : Finset α) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ∃ z ∈ Q, z ≠ x ∧ z ≠ y ∧ Hole F x y z

structure MissingBase (F : Finset (Finset α)) (Q : Finset α) (x y z : α) : Prop where
  unique : MissingAtMostOne F Q
  existsThird : MissingOne F Q
  supp : ∀ A ∈ F, A ⊆ Q
  hx : x ∈ Q
  hy : y ∈ Q
  hz : z ∈ Q
  hxy : x ≠ y
  hzx : z ≠ x
  hzy : z ≠ y
  hole : Hole F x y z

def away (Q : Finset α) (x y z : α) := Q \ ({x,y,z} : Finset α)

theorem mem_away : a ∈ away Q x y z ↔ a ∈ Q ∧ a ≠ x ∧ a ≠ y ∧ a ≠ z := by
  simp [away]

omit [DecidableEq α] in
theorem MissingBase.symm (h : MissingBase F Q x y z) : MissingBase F Q y x z :=
  ⟨h.unique,h.existsThird,h.supp,h.hy,h.hx,h.hz,h.hxy.symm,h.hzy,h.hzx,h.hole.swap⟩

theorem MissingBase.partner (h : MissingBase F Q x y z) (ha : a ∈ away Q x y z) :
    ∃ b ∈ away Q x y z, b ≠ a ∧ Hole F x a b := by
  obtain ⟨haq,hax,hay,haz⟩ := mem_away.mp ha
  obtain ⟨b,hb,hbx,hba,hb'⟩ := h.existsThird x h.hx a haq hax.symm
  have hby : b ≠ y := by
    rintro rfl
    exact haz (h.unique x h.hx b h.hy h.hxy a haq hax hay hb'.end_swap
      z h.hz h.hzx h.hzy h.hole)
  have hbz : b ≠ z := by
    rintro rfl
    exact hay (h.unique x h.hx b h.hz h.hzx.symm a haq hax haz hb'.end_swap
      y h.hy h.hxy.symm h.hzy.symm h.hole.end_swap)
  exact ⟨b,mem_away.mpr ⟨hb,hbx,hby,hbz⟩,hba,hb'⟩

theorem swap_pair_iff (hxy : x ≠ y) (hax : a ≠ x) (hay : a ≠ y)
    (hbx : b ≠ x) (hby : b ≠ y) (hab : a ≠ b) :
    ({a,b} : Finset α) ∈ twins x y (shadow 3 F) ↔ ¬ Hole F x a b ∧ ¬ Hole F y a b := by
  classical
  have h1 : x ∉ ({a,b} : Finset α) := by simp [hax.symm,hbx.symm]
  have h2 : y ∉ ({a,b} : Finset α) := by simp [hay.symm,hby.symm]
  rw [twins_iff (shadow_ac _ _),mem_shadow,mem_shadow,
    card_insert_of_notMem h1,card_insert_of_notMem h2,card_pair hab]
  simp only [Hole,not_not,insert_subset_iff,singleton_subset_iff,true_and]
  exact ⟨fun hh => ⟨hh.2.2.1,hh.2.2.2.1⟩,fun hh => ⟨h1,h2,hh.1,hh.2,hxy⟩⟩

theorem MissingBase.spoke (h : MissingBase F Q x y z) (ha : a ∈ away Q x y z) :
    ({z,a} : Finset α) ∈ twins x y (shadow 3 F) := by
  obtain ⟨haq,hax,hay,haz⟩ := mem_away.mp ha
  rw [swap_pair_iff h.hxy h.hzx h.hzy hax hay haz.symm]
  exact ⟨fun hh => hay (h.unique x h.hx z h.hz h.hzx.symm a haq hax haz hh
    y h.hy h.hxy.symm h.hzy.symm h.hole.end_swap),
    fun hh => hax (h.unique y h.hy z h.hz h.hzy.symm a haq hay haz hh
      x h.hx h.hxy h.hzx.symm h.hole.swap.end_swap)⟩

theorem MissingBase.two (h : MissingBase F Q x y z) (ha : a ∈ away Q x y z) :
    ((away Q x y z).filter fun b => b ≠ a ∧
      ({a,b} : Finset α) ∉ twins x y (shadow 3 F)).card = 2 := by
  obtain ⟨haq,hax,hay,haz⟩ := mem_away.mp ha
  obtain ⟨u,hu,hua,hux⟩ := h.partner ha
  obtain ⟨v,hv,hva,hvy⟩ := h.symm.partner (mem_away.mpr ⟨haq,hay,hax,haz⟩)
  obtain ⟨huq,hux',huy,huz⟩ := mem_away.mp hu
  obtain ⟨hvq,hvy',hvx,hvz⟩ := mem_away.mp hv
  have huv : u ≠ v := by
    rintro rfl
    exact h.hxy (h.unique a haq u huq hua.symm x h.hx hax.symm hux'.symm hux.swap.end_swap
      y h.hy hay.symm huy.symm hvy.swap.end_swap)
  suffices he : (away Q x y z).filter (fun b => b ≠ a ∧
      ({a,b} : Finset α) ∉ twins x y (shadow 3 F)) = {u,v} by rw [he,card_pair huv]
  ext b
  rw [mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hb,hba,hb'⟩
    obtain ⟨hbq,hbx,hby,_⟩ := mem_away.mp hb
    by_cases hx : Hole F x a b
    · exact Or.inl (h.unique x h.hx a haq hax.symm b hbq hbx hba hx u huq hux' hua hux)
    · have hy : Hole F y a b := by
        by_contra hn
        exact hb' ((swap_pair_iff h.hxy hax hay hbx hby hba.symm).mpr ⟨hx,hn⟩)
      exact Or.inr (h.unique y h.hy a haq hay.symm b hbq hby hba hy v hvq hvy' hva hvy)
  · rintro (rfl | rfl)
    · exact ⟨hu,hua,fun he => ((swap_pair_iff h.hxy hax hay hux' huy hua.symm).mp he).1 hux⟩
    · exact ⟨mem_away.mpr ⟨hvq,hvx,hvy',hvz⟩,hva,fun he =>
        ((swap_pair_iff h.hxy hax hay hvx hvy' hva.symm).mp he).2 hvy⟩

end VCShadow.Sections
