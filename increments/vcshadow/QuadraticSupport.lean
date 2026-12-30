import CrossedHoles

/-!
# A uniform finite reduction for dimension three

Count missing triples only on the actual support. The estimate applies to
the original family, not just a minimal subfamily of it. Passing to a
subfamily could increase the cap on missing degrees.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)} {t : ℕ}

def bound3 (t : ℕ) := 203*t*t + 327*t + 131

theorem bound3_eq (t : ℕ) :
    (2*(7*t+4)+4-1)*(2*(7*t+4)+3)+(t+1)*(7*t+5)+1+(7*t+4) = bound3 t := by
  rw [show 2*(7*t+4)+4-1 = 2*(7*t+4)+3 by omega]
  unfold bound3
  ring

theorem Failure3.size_bound (h : Failure3 F) (ht : HoleCap F t) :
    (usedPoints F).card ≤ bound3 t := by
  by_contra! hlarge
  have h1 : 3*t+5 ≤ (usedPoints F).card := by unfold bound3 at hlarge;omega
  have h2 : t*t + 3*t + 3 < (usedPoints F).card := by
    have he : bound3 t = 203*(t*t)+327*t+131 := by unfold bound3;ring
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (usedPoints F).card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((usedPoints F).erase x).card by
    rw [card_erase_of_mem hx];omega)
  obtain ⟨hyx,hyq⟩ := mem_erase.mp hy
  have hxy := hyx.symm
  have hr := rest_count hx hyq hxy
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (rest x y F).card by omega)
  have hzu := (pair_rest_iff.mp hz).1
  have h3 := misses_degree ((direct_first_depth h ht hx hyq hxy h1).2 z hz)
  have hdeg : t*t < (nbr z (twins x y F)).card := by omega
  obtain ⟨w,hw,hdis⟩ := disjoint_thirds h.ac ht hx hyq hxy hzu hdeg
  obtain ⟨hwz,A,ha,_,hwa⟩ := mem_nbr.mp hw
  have hwu := in_used (twins_lift h.ac ha).2.2.1 (mem_insert_of_mem hwa)
  obtain ⟨G,hg,hc,S,⟨c,hcs⟩,hstar,_⟩ := direct_four_petals h ht hx hyq hxy hz hw
    (show 2 ≤ 2*(7*t+4)+4 by omega) ((bound3_eq t).trans_lt hlarge)
  have hcommon (B : Finset α) (hb : B ∈ G) : c ∈ B := (hstar B hb).1 hcs
  have hpair := crossed_hole h ht hx hyq hxy hzu hwu hwz.symm h1 hg hcommon hc.ge
  exact disjoint_left.mp hdis (mem_inter.mp hpair).1 (mem_inter.mp hpair).2

theorem bounded_missing_shadow (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ 3) (hl : Large 3 F) (ht : HoleCap F t)
    (hq : bound3 t < (usedPoints F).card) :
    F.card ≤ (shadow 3 F).card ∧ (F.card = (shadow 3 F).card ↔ Layer 3 F) := by
  by_cases hlt : F.card < (shadow 3 F).card
  · exact ⟨hlt.le,fun he => (hlt.ne he).elim,layer_eq_card⟩
  have hL : Layer 3 F := by
    by_contra hn
    exact hq.not_ge (Failure3.size_bound ⟨hne,hac,hv,hl,le_of_not_gt hlt,hn⟩ ht)
  exact ⟨(layer_eq_card hL).le,fun _ => hL,layer_eq_card⟩

theorem dimension_three_finite_iff (t : ℕ) :
    (∀ G : Finset (Finset α), Failure3 G → HoleCap G t → False) ↔
    (∀ G : Finset (Finset α), (usedPoints G).card ≤ bound3 t →
      Failure3 G → HoleCap G t → False) := by
  constructor
  · exact fun h G _ => h G
  · exact fun h G hg ht => h G (hg.size_bound ht) hg ht

end VCShadow.Sections
#print axioms VCShadow.Sections.Failure3.size_bound
#print axioms VCShadow.Sections.bounded_missing_shadow
#print axioms VCShadow.Sections.dimension_three_finite_iff
