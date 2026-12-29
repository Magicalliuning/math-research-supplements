import Dilution
import Growth

/-!
# Arbitrarily wide complete blocks retain full growth

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/

namespace Sum301
open scoped Classical

theorem strip (P : ℕ → Prop) (closed : ∀ x, P x → P (x/10))
    {x : ℕ} (h : P x) (k : ℕ) : P (x/10^k) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    have hs := closed _ ih
    rwa [Nat.div_div_eq_div_mul, ←pow_succ] at hs

/-- Count missing children in whole blocks. Only the empty word may
receive a free exception to the implication that a full node is good. -/
theorem full_count (P G : ℕ → Prop) (closed : ∀ x, P x → P (x/10))
    (n k : ℕ) (rule : ∀ p, 0 < p → (∀ d < 10^k, P (10^k*p+d)) → G p) :
    (levels P (n+k)).card ≤
      (10^k-1)*(levels P n).card + 1 + (levels G n).card := by
  let W := 10^k
  have hw : 0 < W := by unfold W; positivity
  let A := levels P n
  let U := A ×ˢ Finset.range W
  let V := U.filter fun z => P (W*z.1+z.2)
  have miss : A ⊆ (U \ V).image Prod.fst ∪ insert 0 (levels G n) := by
    intro p hp
    by_cases h0 : p = 0
    · simp [h0]
    by_cases all : ∀ d < W, P (W*p+d)
    · apply Finset.mem_union_right
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hp).1,rule p (by omega) all⟩)
    push Not at all
    obtain ⟨d,hd,h⟩ := all
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(p,d), Finset.mem_sdiff.mpr
      ⟨Finset.mem_product.mpr ⟨hp,Finset.mem_range.mpr hd⟩,
        fun hv => h (Finset.mem_filter.mp hv).2⟩,rfl⟩)
  have found : levels P (n+k) ⊆ V.image (fun z => W*z.1+z.2) := by
    intro x hx
    obtain ⟨hr,hp⟩ := Finset.mem_filter.mp hx
    have e : W*(x/W)+x%W=x := by rw [Nat.add_comm,Nat.mod_add_div]
    have hq : x/W < 10^n := (Nat.div_lt_iff_lt_mul hw).mpr (by
      unfold W; rw [← pow_add]; exact Finset.mem_range.mp hr)
    refine Finset.mem_image.mpr ⟨(x/W,x%W), Finset.mem_filter.mpr ⟨?_,?_⟩,e⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hq,strip P closed hp k⟩, Finset.mem_range.mpr (Nat.mod_lt x hw)⟩
    · change P (W*(x/W)+x%W)
      rwa [e]
  have h1 := (Finset.card_le_card miss).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le (Finset.card_insert_le _ _)))
  have h2 := (Finset.card_le_card found).trans Finset.card_image_le
  have ht := Finset.card_sdiff_add_card_eq_card (show V ⊆ U from Finset.filter_subset _ _)
  have eu : U.card = (W-1)*A.card + A.card := by
    unfold U
    rw [Finset.card_product,Finset.card_range,← Nat.succ_mul,
      show (W-1).succ=W by omega, Nat.mul_comm]
  change (levels P (n+k)).card ≤ (W-1)*A.card+1+(levels G n).card
  omega

/-- If a prefix-closed dictionary has full power-scale growth, the
positive nodes that have all children at depth k already have full growth. -/
theorem full_nodes (P G : ℕ → Prop) (closed : ∀ x, P x → P (x/10))
    (k : ℕ) (rule : ∀ p, 0 < p → (∀ d < 10^k, P (10^k*p+d)) → G p)
    (hg : FullGrowth P) : FullGrowth G := by
  by_contra bad
  let W := 10^k
  have hw : 0 < W := by unfold W; positivity
  obtain ⟨K,hK⟩ := dilute bad (4*W) (by positivity)
  let F := 10^(K+1)
  let D := W*F
  have hf : 4 ≤ F := by
    have : 10 ≤ F := Nat.le_self_pow (by omega : K+1 ≠ 0) 10
    omega
  have big : K < F := by
    have : K+1 < F := Nat.lt_pow_self (by decide)
    omega
  have df : F ≤ D := Nat.le_mul_of_pos_left F hw
  have hd : 1 < D := by omega
  have de : D = 10^(k+(K+1)) := (pow_add 10 k (K+1)).symm
  have bound (j : ℕ) : (below P (D^j)).card ≤ (D-1)^j := by
    induction j with
    | zero =>
      rw [pow_zero,pow_zero]
      exact (Finset.card_filter_le (Finset.range 1) P).trans (by rw [Finset.card_range])
    | succ j ih =>
      let J := (D-1)^j
      let n := (k+(K+1))*j + (K+1)
      have hj : 0 < J := Nat.pow_pos (by omega)
      have hn : 10^n = D^j*F := by unfold n F;rw [pow_add,pow_mul,←de]
      have he : 10^(n+k) = D^(j+1) := by
        rw [pow_add,hn,pow_succ,Nat.mul_assoc]
        exact congrArg (D^j * ·) (Nat.mul_comm F W)
      have input : (levels P n).card ≤ F*J := by
        rw [show D^j=10^((k+(K+1))*j) by rw [pow_mul,←de]] at ih
        have h := capacity P closed ((k+(K+1))*j) (K+1)
        exact h.trans (Nat.mul_le_mul_left F ih)
      have rare := hK D (by omega) (j+1) (by omega)
      have small : 4*(levels G n).card ≤ F*J := by
        apply Nat.le_of_mul_le_mul_left _ hw
        have sub : levels G n ⊆ below G (D^(j+1)) := by
          intro x hx
          obtain ⟨hx,hg'⟩ := Finset.mem_filter.mp hx
          rw [←he]
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hx).trans_le
            (Nat.pow_le_pow_right (by decide) (Nat.le_add_right n k))),hg'⟩
        rw [←Nat.mul_assoc W 4,Nat.mul_comm W 4,←Nat.mul_assoc W F]
        refine (Nat.mul_le_mul_left _ (Finset.card_le_card sub)).trans (rare.trans ?_)
        rw [pow_succ']
        exact Nat.mul_le_mul_right J (Nat.sub_le D 1)
      have fl : 4*J ≤ F*J := Nat.mul_le_mul_right _ hf
      have hlim := (full_count P G closed n k rule).trans
        (Nat.add_le_add_left (le_refl (levels G n).card) _)
      have hcap := Nat.mul_le_mul_left (W-1) input
      have es : (W-1)*(F*J) + F*J = D*J := by
        rw [←Nat.succ_mul, show (W-1).succ=W by omega,←Nat.mul_assoc]
      have ep : (D-1)^(j+1) + J = D*J := by
        rw [pow_succ', show (D-1)^j = J from rfl, ← Nat.succ_mul,
          show (D-1).succ=D by omega]
      rw [←he]
      change (levels P (n+k)).card ≤ _
      change (levels P (n+k)).card ≤ (W-1)*(levels P n).card + 1 + (levels G n).card at hlim
      omega
  obtain ⟨j,hj⟩ := hg D hd
  exact (hj (below P (D^j)) (fun x hx hp => Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hx,hp⟩)).not_ge (bound j)

end Sum301
