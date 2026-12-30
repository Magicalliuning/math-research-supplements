import CubePivotal

/-! For two cuts sharing e, count a pivotal state with only the bits
actually missing. Such a state cannot miss both cuts in their entirety. -/
noncomputable section
open Finset
open scoped Classical
namespace BitEntropy

variable {E ι : Type*} [DecidableEq E] {A : Finset E → Prop}
  {D : ι → Finset E} {B : ι → Finset E → Prop}
  {F : Finset E} {e : E} {i j : ι} {r : ℕ}

def space (S z : Finset E) : ℝ := 2^(S \ z).card-1
def boundary (A : Finset E → Prop) (e : E) (F : Finset E) :=
  cells (F.erase e) ∅ (pivot A e)

theorem discounted (h : Rules A D B) (hi : e ∈ D i) (F : Finset E) :
    cnt F ∅ A ≤ ∑ z ∈ boundary A e F, space (F ∩ D i) z := by
  let J := cells F ∅ A
  let P := boundary A e F
  let U := fun z : Finset E => ((F ∩ D i) \ z).powerset.erase ∅
  let T := fun z => (U z).image (fun x => z ∪ x)
  have hs : J ⊆ P.biUnion T := by
    intro x hx
    obtain ⟨hxF,hc⟩ := mem_filter.mp hx
    rw [empty_union] at hc
    have ha := h.mono (subset_insert e x) hc
    obtain ⟨z,hz,he,he',hd,hz'⟩ := h.pivotal hi (mem_insert_self e x) ha
    have hz₀ : z ⊆ x := fun a ha' => (mem_insert.mp (hz ha')).resolve_left
      (fun eq => he' (eq ▸ ha'))
    have hx₀ := mem_powerset.mp hxF
    have hp : z ∈ P := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (fun a haz => mem_erase.mpr
        ⟨fun eq => he' (eq ▸ haz),hx₀ (hz₀ haz)⟩),?_⟩
      rw [empty_union]
      exact ⟨hd,hz'⟩
    apply mem_biUnion.mpr
    refine ⟨z,hp,mem_image.mpr ⟨x \ z,?_,union_sdiff_of_subset hz₀⟩⟩
    apply mem_erase.mpr
    refine ⟨fun heq => ?_,mem_powerset.mpr ?_⟩
    · have eq := union_sdiff_of_subset hz₀
      rw [heq,union_empty] at eq
      exact hd (eq.symm ▸ hc)
    intro a haa
    obtain ⟨hax,haz⟩ := mem_sdiff.mp haa
    refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨hx₀ hax,?_⟩,haz⟩
    by_contra hn
    have hm : a ∈ insert e x \ D i := mem_sdiff.mpr ⟨mem_insert_of_mem hax,hn⟩
    rw [← he] at hm
    exact haz (mem_sdiff.mp hm).1
  have hc : J.card ≤ ∑ z ∈ P, (U z).card := by
    refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
    exact sum_le_sum fun _ _ => card_image_le
  have hu (z : Finset E) : ((U z).card:ℝ) = space (F ∩ D i) z := by
    unfold U space
    rw [card_erase_of_mem (by simp),card_powerset,Nat.cast_sub (one_le_pow₀ (by decide))]
    push_cast
    rfl
  have hc' := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [Nat.cast_sum] at hc'
  simp_rw [hu] at hc'
  exact hc'

lemma shared_budget {S T z : Finset E} (hs : S.card = r) (ht : T.card = r)
    (hh : (S ∩ z).Nonempty ∨ (T ∩ z).Nonempty) :
    4*(space S z+space T z) ≤ 6*((2:ℝ)^r-1) := by
  have weak (W : Finset E) (he : W.card = r) : space W z ≤ (2:ℝ)^r-1 := by
    unfold space
    exact sub_le_sub (pow_le_pow_right₀ (by norm_num)
      ((card_le_card (sdiff_subset : W \ z ⊆ W)).trans he.le)) le_rfl
  have strong (W : Finset E) (he : W.card = r) (h : (W ∩ z).Nonempty) :
      2*space W z ≤ (2:ℝ)^r-2 := by
    have hl : (W \ z).card+1 ≤ r := by
      have := card_sdiff_add_card_inter W z
      have := card_pos.mpr h
      omega
    have hh' := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl
    rw [pow_succ] at hh'
    unfold space
    linarith
  rcases hh with h|h
  · linarith only [strong S hs h,weak T ht]
  · linarith only [strong T ht h,weak S hs]

theorem shared_controller (h : Rules A D B) (hi : e ∈ D i) (hj : e ∈ D j)
    (h₁ : (F ∩ D i).card = r) (h₂ : (F ∩ D j).card = r)
    (hp : ∀ z ∈ boundary A e F,
      ((F ∩ D i) ∩ z).Nonempty ∨ ((F ∩ D j) ∩ z).Nonempty) :
    4*cnt F ∅ A ≤ 3*((2:ℝ)^r-1)*cnt (F.erase e) ∅ (pivot A e) := by
  have ha := discounted h hi F
  have hb := discounted h hj F
  have he := sum_le_sum (s := boundary A e F) (fun z hz => shared_budget h₁ h₂ (hp z hz))
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at he
  change 4*cnt F ∅ A ≤ 3*((2:ℝ)^r-1)*((boundary A e F).card:ℝ)
  linarith only [ha,hb,he]

#print axioms discounted
#print axioms shared_controller
end BitEntropy
