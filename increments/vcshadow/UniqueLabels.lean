import SmallCoreLabels

/-!
# Two unavoidable labels at a strict trace excess

If all but at most one of the unique omissions have alternative
representatives, the center has enough spare coordinates to realize
every trace through order d in the shadow. Hence two representatives
are irreplaceable, and there cannot be any configuration avoiding both.
-/
namespace VCShadow.FieldProof
open Finset
variable {α : Type*} [DecidableEq α] {U : Finset (Finset α)}
    {Q R A B C : Finset α} {x y : α}

def Repeat (U : Finset (Finset α)) (Q : Finset α) (x : α) : Prop :=
  ∃ B ∈ U, CoPoint U B x ∧ ∃ w ∉ Q, CoPoint U B w

omit [DecidableEq α] in
theorem same_missing (hb : B ∈ U) (hx : CoPoint U B x)
    (hy : CoPoint U C x) : B = C :=
  by_contra fun hn => hx.1 (hy.2 B hb hn)

theorem Labels.few_repeats (h : Labels U Q A) :
    ∃ D ⊆ Q, D.card ≤ (A \ Q).card ∧ ∀ i ∈ Q, i ∉ D → ¬ Repeat U Q i := by
  classical
  let D := Q.filter (Repeat U Q)
  have hd : D ⊆ Q := filter_subset _ _
  have chooseW (i : α) (hi : i ∈ D) :
      ∃ w ∈ A \ Q, ∃ B ∈ U, CoPoint U B i ∧ CoPoint U B w := by
    obtain ⟨hiq,B,hB,hbi,w,hw,hbw⟩ := mem_filter.mp hi
    have hab : A ≠ B := fun he => hbi.1 (he ▸ h.inside hiq)
    exact ⟨w,mem_sdiff.mpr ⟨hbw.2 A h.center hab,hw⟩,B,hB,hbi,hbw⟩
  choose! f hf hboth using chooseW
  have hi : Set.InjOn f D := by
    intro i hi j hj he
    obtain ⟨B,hb,hbi,hb'⟩ := hboth i hi
    obtain ⟨C,_,hcj,hc'⟩ := hboth j hj
    have heq := same_missing hb hb' (he.symm ▸ hc')
    exact h.apart B hb i (hd hi) j (hd hj) hbi.1 (heq.symm ▸ hcj.1)
  exact ⟨D,hd,card_le_card_of_injOn f hf hi,
    fun i hi hn hrep => hn (mem_filter.mpr ⟨hi,hrep⟩)⟩

theorem Labels.unavoidable (h : Labels U Q A) (hh : (A \ Q).card + 2 ≤ Q.card) :
    ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧
      ∀ R C, Labels U R C → x ∈ R ∨ y ∈ R := by
  obtain ⟨D,hd,hc,honly⟩ := h.few_repeats
  have htwo : 1 < (Q \ D).card := by rw [card_sdiff_of_subset hd];omega
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp htwo
  obtain ⟨hxq,hxd⟩ := mem_sdiff.mp hx
  obtain ⟨hyq,hyd⟩ := mem_sdiff.mp hy
  refine ⟨x,hxq,y,hyq,hxy,?_⟩
  intro R C hr
  have ha (i : α) (hiq : i ∈ Q) (hid : i ∉ D) (hir : i ∉ R) : i ∉ C := by
    obtain ⟨B,hb,hbi⟩ := h.own _ hiq
    by_cases he : B = C
    · exact he ▸ hbi.1
    obtain ⟨w,hw,hbw⟩ := hr.others B hb he
    have hwq : w ∈ Q := by_contra fun hn =>
      honly i hiq hid ⟨B,hb,hbi,w,hn,hbw⟩
    exact (hir ((h.apart B hb w hwq i hiq hbw.1 hbi.1) ▸ hw)).elim
  by_contra! hn
  exact hxy (h.apart _ hr.center x hxq y hyq (ha _ hxq hxd hn.1) (ha _ hyq hyd hn.2))

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.Labels.unavoidable
