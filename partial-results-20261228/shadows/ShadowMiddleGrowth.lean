import ShadowSwap

/-!
# Growth of a residual set by any point

On a complete auxiliary layer of complements, expand evaluation at
the chosen set using dual d-rows. Each contributing row can be moved
by one transposition so that its test also detects the new point.
-/

namespace VCShadow

open Finset

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
variable {Q E W T : Finset α} {d r s : ℕ} {i j : α} {f : Finset α → ℚ}
variable {μ : F → ℚ}

theorem complementRule_general (Q : Finset α) {μ : F → ℚ}
    (hs : ∀ A ∈ F, A ⊆ Q) (hr : ∀ A ∈ F, A.card = s)
    (hq : Q.card = s + r) : OnLayer Q r (complementRule Q μ) := by
  intro g hg
  change ∑ A : F, μ A * g (Q \ A.val) = 0
  refine sum_eq_zero ?_
  intro A _
  have hc : (Q \ A.val).card = r := by
    rw [card_sdiff_of_subset (hs _ A.property),hr _ A.property]
    omega
  rw [hg _ sdiff_subset hc,mul_zero]

theorem flip_below (Q B : Finset α) (μ : F → ℚ) (i j : α) :
    flipRule (complementRule Q μ) i j (belowFn B) = moment μ (Q \ flipSet i j B) := by
  have he : belowFn B ∘ flipSet i j = belowFn (flipSet i j B) := by
    ext X
    simp [belowFn,flip_subset]
  change complementRule Q μ (belowFn B ∘ flipSet i j) = _
  rw [he,complementRule_below]

theorem dual_eval (h : Function.Injective (incidence d F))
    (b : shadow d F → F → ℚ) (hb : ∀ U, Dual d F U.val (b U))
    (Q : Finset α) (A : F) (f : Finset α → ℚ)
    (han : ∀ U : shadow d F, U.val ⊆ A.val → complementRule Q (b U) f = 0) :
    f (Q \ A.val) = 0 := by
  let ν := fun C : F => if C = A then (1 : ℚ) else 0
  have he : complementRule Q ν f = f (Q \ A.val) := by
    change ∑ C : F, ν C * f (Q \ C.val) = _
    simp [ν,ite_mul]
  rw [← he]
  change ∑ C : F, ν C * f (Q \ C.val) = 0
  rw [← dual_sum h b hb ν]
  simp only [sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_eq_zero ?_
  intro U _
  rw [← mul_sum]
  by_cases hu : U.val ⊆ A.val
  · exact mul_eq_zero_of_right _ (han U hu)
  · have hz : moment ν U.val = 0 := by
      refine sum_eq_zero ?_
      intro C _
      by_cases hca : C = A
      · subst C
        exact if_neg hu
      · simp [ν,hca]
    rw [hz,zero_mul]

variable [Fintype α]

theorem Middle.growth_test {μ : W.powersetCard s → ℚ} (h : Middle d r F Q)
    (he : E ∈ shadow r F)
    (hf : SeparatesAt d r Q E F f)
    (hmin : ∀ g : Finset α → ℚ, SeparatesAt d r Q E F g →
        (active Q r f).card ≤ (active Q r g).card)
    (hi : i ∈ Q \ E) (hforbid : ¬ InHull F (insert i E))
    (hspace : d < (Q \ E).card) (ht : T ⊆ Q \ E)
    (hμ : Dual d (W.powersetCard s) T μ)
    (hw : W ⊆ Q) (hq : Q.card = s+r)
    (hb : Balanced d (W.powersetCard s) (fun _ => 1) (s : ℚ)) :
    complementRule Q μ f = 0 := by
  have hnot : ¬Q \ E ⊆ T := by
    intro hh
    have := card_le_card hh
    rw [hμ.size] at this
    omega
  obtain ⟨j,hj⟩ := sdiff_nonempty.mpr hnot
  obtain ⟨hj',hjt⟩ := mem_sdiff.mp hj
  have hiq := (mem_sdiff.mp hi).1
  have hjq := (mem_sdiff.mp hj').1
  have hie := (mem_sdiff.mp hi).2
  have hje := (mem_sdiff.mp hj').2
  have hl : OnLayer Q r (complementRule Q μ) := complementRule_general Q
    (fun A ha => (mem_powersetCard.mp ha).1.trans hw)
    (fun A ha => (mem_powersetCard.mp ha).2) hq
  have hk (B : Finset α) (hbf : B ∈ F) (hlt : r < B.card) :
      flipRule (complementRule Q μ) i j (belowFn B) = 0 := by
    rw [flip_below]
    have hc : (Q \ flipSet i j B).card ≤ d := by
      have hs := h.supp B hbf
      have hs' : flipSet i j B ⊆ Q := flip_subset.mpr (by rwa [flip_fixed hiq hjq])
      have hbound := h.upper B hbf hlt
      rw [card_sdiff_of_subset hs] at hbound
      rwa [card_sdiff_of_subset hs',flip_card]
    apply hμ.off hb hc
    intro hsub
    have h1 : insert j E ⊆ flipSet i j B := by
      intro x hx
      have hxQ : x ∈ Q := by
        rcases mem_insert.mp hx with rfl | hxe
        · exact hjq
        · obtain ⟨_, A, ha, hea⟩ := mem_shadow.mp he
          exact h.supp A ha (hea hxe)
      by_contra hn
      have hxt := hsub (mem_sdiff.mpr ⟨hxQ,hn⟩)
      rcases mem_insert.mp hx with rfl | hxe
      · exact hjt hxt
      · exact (mem_sdiff.mp (ht hxt)).2 hxe
    have h2 : insert i E ⊆ B := by
      have h3 := flip_subset.mpr h1
      have heq : flipSet i j (insert j E) = insert i E := by
        unfold flipSet
        rw [image_insert,Equiv.swap_apply_right]
        exact congrArg (insert i) (flip_away hie hje)
      rwa [heq] at h3
    exact hforbid ⟨B,hbf,h2⟩
  have h0 := h.test_swapped he hf hmin hi hj' (hl.flip hiq hjq) hk
  change complementRule Q μ ((f ∘ flipSet i j) ∘ flipSet i j) = 0 at h0
  simpa only [Function.comp_def,flip_twice] using h0

theorem Middle.grow (h : Middle d r F Q) (hd : 1 ≤ d) (hq : r+d < Q.card)
    (he : E ∈ shadow r F) (hn : E ∉ F) (hi : i ∈ Q \ E) :
    InHull F (insert i E) := by
  classical
  by_contra hforbid
  obtain ⟨f,hf,hmin⟩ := h.min_test he hn
  obtain ⟨hc,B,hB,hEB⟩ := mem_shadow.mp he
  have hEQ := hEB.trans (h.supp B hB)
  let s := Q.card-r
  have hs : d < s := by unfold s; omega
  have hsr : Q.card = s+r := by unfold s; omega
  have hsE : (Q \ E).card = s := by unfold s; rw [card_sdiff_of_subset hEQ,hc]
  have hlarge := h.large
  obtain ⟨W,hew,hwq,hw⟩ := exists_subsuperset_card_eq
    (show Q \ E ⊆ Q from sdiff_subset) (by omega : (Q \ E).card ≤ s+d) (by omega)
  let G := W.powersetCard s
  have hL : Layer d G := ⟨s,W,hs,hw,rfl⟩
  obtain ⟨_,ha,hv,hm⟩ := layer_admissible hL
  have hbal : Balanced d G (fun _ => 1) (s : ℚ) := by
    refine ⟨hm,fun _ => zero_lt_one,?_⟩
    intro A hA
    have hcard : A.card = s := (mem_powersetCard.mp hA).2
    simp [hcard]
  have hinj := link_incidence_injective hd ha hv hm
    (link_equations_of_weight hm _ _ hbal.pos hbal.total)
  have hsur : Function.Surjective (incidence d G) := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := incidence d G) ?_).mp hinj
    simpa only [Module.finrank_pi,Fintype.card_coe] using layer_eq_card hL
  choose b hb using of_incidence_surjective hsur
  let A : G := ⟨Q \ E,mem_powersetCard.mpr ⟨hew,hsE⟩⟩
  have hz := dual_eval hinj b hb Q A f (fun U hu =>
    h.growth_test he hf hmin hi hforbid (by omega) hu (hb U) hwq hsr hbal)
  have heq : Q \ A.val = E := by
    change Q \ (Q \ E) = E
    ext x
    simp only [mem_sdiff]
    have hh : x ∈ E → x ∈ Q := fun h' => hEQ h'
    tauto
  rw [heq, hf.one] at hz
  exact one_ne_zero hz

end VCShadow
