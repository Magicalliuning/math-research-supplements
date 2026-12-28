import ShadowRectangles
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Returning from profile counts to set counts

The successive differences of the first half of a row of Pascal's
triangle are positive. Thus equality of set counts forces equality
of all the rectangular counts.
-/

namespace VCShadow.Blocks

open Finset

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {X Y : Finset α}
variable {d p q a b u v : ℕ} {K : Finset (ℕ × ℕ)}

theorem System.profile_card (h : System F X Y) {P : ℕ × ℕ} (hp : P ∈ grid F X Y) :
    (F.filter (fun A => prof X Y A = P)).card = X.card.choose P.1 * Y.card.choose P.2 := by
  rw [← card_powersetCard, ← card_powersetCard, ← card_product]
  refine card_bij (fun A _ => (A ∩ X, A ∩ Y)) ?_ ?_ ?_
  · intro A ha
    obtain ⟨_, he⟩ := mem_filter.mp ha
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, congrArg Prod.fst he⟩,
      mem_powersetCard.mpr ⟨inter_subset_right, congrArg Prod.snd he⟩⟩
  · intro A ha B hb he
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    change A ∩ X = B ∩ X at hx
    change A ∩ Y = B ∩ Y at hy
    exact (split_set (h.supp _ (mem_filter.mp ha).1)).symm.trans
      ((congrArg₂ (· ∪ ·) hx hy).trans (split_set (h.supp _ (mem_filter.mp hb).1)))
  · rintro ⟨A,B⟩ hmem
    obtain ⟨ha,hb⟩ := mem_product.mp hmem
    obtain ⟨hax, hca⟩ := mem_powersetCard.mp ha
    obtain ⟨hby, hcb⟩ := mem_powersetCard.mp hb
    have hp' : prof X Y (A ∪ B) = P := by
      rw [split_profile h.disj hax hby, hca, hcb]
    refine ⟨A ∪ B, mem_filter.mpr ⟨h.full _ hp A hax B hby hca hcb, hp'⟩, ?_⟩
    apply Prod.ext
    · change (A ∪ B) ∩ X = A
      exact Subset.antisymm (fun i hi =>
        (mem_union.mp (mem_inter.mp hi).1).resolve_right
          (fun hib => disjoint_left.mp h.disj (mem_inter.mp hi).2 (hby hib)))
        (subset_inter subset_union_left hax)
    · change (A ∪ B) ∩ Y = B
      exact Subset.antisymm (fun i hi =>
        (mem_union.mp (mem_inter.mp hi).1).resolve_left
          (fun hia => disjoint_left.mp h.disj (hax hia) (mem_inter.mp hi).2))
        (subset_inter subset_union_right hby)

theorem System.count (h : System F X Y) :
    F.card = ∑ P ∈ grid F X Y, X.card.choose P.1 * Y.card.choose P.2 := by
  have he := sum_fiberwise_of_maps_to (s := F) (t := grid F X Y) (g := prof X Y)
    (fun A ha => mem_image_of_mem _ ha) (fun _ => (1 : ℕ))
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at he
  rw [← he]
  exact sum_congr rfl fun _ hp => h.profile_card hp

def width (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => p.choose (k + 1) - p.choose k

theorem width_pos (h : 2 * u ≤ p) : 0 < width p u := by
  cases u with
  | zero => simp [width]
  | succ k =>
    have hx : p.choose k * (k + 1) < p.choose k * (p - k) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))
    rw [← Nat.choose_succ_right_eq] at hx
    exact Nat.sub_pos_of_lt (Nat.lt_of_mul_lt_mul_right hx)

theorem width_sum (h : 2 * u ≤ p) :
    ∑ i ∈ range (u + 1), width p i = p.choose u := by
  induction u with
  | zero => simp [width]
  | succ i ih =>
    have hpos := width_pos (p := p) (u := i+1) h
    rw [sum_range_succ, ih (by omega), width]
    rw [width] at hpos
    omega

theorem choose_width (h : a ≤ p) :
    p.choose a = ∑ u ∈ range (p+1), if u ≤ a ∧ a + u ≤ p then width p u else 0 := by
  rw [← sum_filter]
  have he : ((range (p+1)).filter fun u => u ≤ a ∧ a + u ≤ p) =
      range (min a (p-a) + 1) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [he, width_sum (by omega)]
  rcases le_total a (p-a) with hl | hl
  · rw [min_eq_left hl]
  · rw [min_eq_right hl, Nat.choose_symm h]

theorem profile_width (ha : a ≤ p) (hb : b ≤ q) :
    p.choose a * q.choose b =
    ∑ u ∈ range (p+1), ∑ v ∈ range (q+1),
      if u ≤ a ∧ a + u ≤ p ∧ v ≤ b ∧ b + v ≤ q then width p u * width q v else 0 := by
  rw [choose_width ha, choose_width hb, sum_mul]
  refine sum_congr rfl ?_
  intro u _
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro v _
  by_cases hu : u ≤ a ∧ a + u ≤ p
  · simp [hu.1, hu.2]
  · by_cases huh : u ≤ a
    · simp [huh, show ¬ a + u ≤ p from fun hh => hu ⟨huh, hh⟩]
    · simp [huh]

def total (p q : ℕ) (K : Finset (ℕ × ℕ)) : ℕ :=
  ∑ u ∈ range (p+1), ∑ v ∈ range (q+1),
    (rect K p q u v).card * (width p u * width q v)

theorem System.total (h : System F X Y) :
    F.card = Blocks.total X.card Y.card (grid F X Y) := by
  unfold Blocks.total
  have hsum (i j : ℕ) : (rect (grid F X Y) X.card Y.card i j).card *
      (width X.card i * width Y.card j) =
      ∑ P ∈ grid F X Y, if i ≤ P.1 ∧ P.1 + i ≤ X.card ∧ j ≤ P.2 ∧ P.2 + j ≤ Y.card
        then width X.card i * width Y.card j else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id]
    rfl
  simp_rw [hsum]
  rw [sum_comm]
  simp_rw [sum_comm (s := range (X.card+1)) (t := grid F X Y)]
  rw [sum_comm, h.count]
  refine sum_congr rfl ?_
  intro P hp
  obtain ⟨ha, hb⟩ := grid_bounds hp
  rw [profile_width ha hb, sum_comm]

theorem System.inequality (h : System F X Y) (hac : IsAC F)
    (hvc : F.vcDim ≤ d) (hl : Large d F) : F.card ≤ (shadow d F).card := by
  rw [h.total, (h.down d).total]
  exact sum_le_sum fun u _ => sum_le_sum fun v _ =>
    Nat.mul_le_mul_right _ (h.rect_le hac hvc hl u v)

theorem System.rect_eq (h : System F X Y) (hac : IsAC F)
    (hvc : F.vcDim ≤ d) (hl : Large d F) (he : F.card = (shadow d F).card)
    (u v : ℕ) :
    (rect (grid F X Y) X.card Y.card u v).card =
    (rect (grid (shadow d F) X Y) X.card Y.card u v).card := by
  by_cases hxy : 2 * u ≤ X.card ∧ 2 * v ≤ Y.card
  · rw [h.total, (h.down d).total] at he
    unfold Blocks.total at he
    have rowle (i j : ℕ) := Nat.mul_le_mul_right (width X.card i * width Y.card j)
      (h.rect_le hac hvc hl i j)
    have hu := (sum_eq_sum_iff_of_le
      (fun i (_ : i ∈ range (X.card+1)) =>
        sum_le_sum (s := range (Y.card+1)) fun j _ => rowle i j)).mp he
      u (mem_range.mpr (by omega))
    have hv := (sum_eq_sum_iff_of_le
      (fun j (_ : j ∈ range (Y.card+1)) => rowle u j)).mp hu
      v (mem_range.mpr (by omega))
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (width_pos hxy.1) (width_pos hxy.2)) hv
  · have hz (K : Finset (ℕ × ℕ)) : rect K X.card Y.card u v = ∅ := by
      ext P
      simp only [rect_iff, notMem_empty, iff_false]
      rintro ⟨_, h1, h2, h3, h4⟩
      omega
    rw [hz, hz]

end VCShadow.Blocks
