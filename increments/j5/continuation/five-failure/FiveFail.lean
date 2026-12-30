import FivePencils

/-! Exact failure on five positions even though deleting any one
of them permits simultaneous certification on the other seven.
This concerns prices, with no assertion of block-positive realization. -/
noncomputable section
open Set
namespace Qutrit.CommonList.Five

theorem base_tight : bill (fees false) x = x 8 := by
  rw [price_x]
  norm_num [fees,numer_at,x,Fin.ext_iff]

theorem excess : bill (fees true) x = x 8 + 160/101036000 := by
  rw [price_x]
  norm_num [fees,numer_at,x,Fin.ext_iff]

theorem fails : ¬ ValidOn (↑support) (fees true) := by
  intro h
  have h' := h x x_ok.1 x_ok.2
  rw [excess] at h'
  have hpos : (0:ℝ) < 160/101036000 := by positivity
  exact (lt_add_of_pos_right (x 8) hpos).not_ge h'

theorem agreement (i : Fin 8) (hi : i ≠ 5) : fees true i = fees false i := by
  have h : i.val ≠ 5 := by omega
  unfold fees
  simp only [numer_at,if_neg h]

theorem deletion (T : Finset (Fin 8)) :
    ValidOn (↑T) (fees true) ↔ ¬ support ⊆ T := by
  constructor
  · intro h ht
    exact fails (fun y hy hu => h y hy fun i hi => hu i (fun h' => hi (ht h')))
  · intro hn
    have he : ∃ k : Fin 5, removed k ∉ T := by
      by_contra! hh
      apply hn
      intro i hi
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
      exact hh k
    obtain ⟨k,hk⟩ := he
    exact missing_one (k := k) hk

theorem minimum_width :
    (∀ T : Finset (Fin 8), T.card ≤ 4 → ValidOn (↑T) (fees true)) ∧
    (∃ T : Finset (Fin 8), T.card = 5 ∧ ¬ ValidOn (↑T) (fees true)) ∧
    Valid (fees false) ∧ (∀ i, i ≠ 5 → fees true i = fees false i) ∧
    ¬ Valid (fees true) :=
  ⟨all_four,⟨support,card_support,fails⟩,baseline,agreement,
    fun h => fails (fun y hy _ => h y hy)⟩

#print axioms base_tight
#print axioms agreement
#print axioms excess
#print axioms deletion
#print axioms minimum_width
end Qutrit.CommonList.Five
