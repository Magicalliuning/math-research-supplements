import ShadowTestFunctions

/-!
# Projection onto the occupied r-shadow preserves low degree at equality

For tests vanishing on the actual members at rank r, the projection
annihilates every signed sum killing the upper members. In particular
it still has degree at most d on the slice.
-/

namespace VCShadow

open Finset

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {Q : Finset α}
variable {d r : ℕ} {l : SumRule α} {f : Finset α → ℚ}

def mask (G : Finset (Finset α)) (f : Finset α → ℚ) (X : Finset α) : ℚ :=
  if X ∈ G then f X else 0

def weightedSum (G : Finset (Finset α)) (ν : G → ℚ) : SumRule α where
  toFun f := ∑ U : G, ν U * f U.val
  map_add' f g := by simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' a f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun U _ => mul_left_comm _ _ _

theorem mask_eval (F : Finset (Finset α)) (r : ℕ) (l : SumRule α) (f : Finset α → ℚ) :
    l (mask (shadow r F) f) = weightedSum _ (readRule F r l) f := by
  have hfn : mask (shadow r F) f = ∑ U : shadow r F, f U.val • pointFn U.val := by
    funext X
    rw [sum_apply]
    by_cases hx : X ∈ shadow r F
    · let U : shadow r F := ⟨X,hx⟩
      rw [sum_eq_single U]
      · simp [mask,pointFn,U,hx]
      · intro V _ hne
        have hn : X ≠ V.val := fun h => hne (Subtype.ext h.symm)
        simp [pointFn,hn]
      · exact fun hn => (hn (mem_univ _)).elim
    · rw [mask, if_neg hx]
      refine (sum_eq_zero ?_).symm
      intro V _
      have hn : X ≠ V.val := fun h => hx (h.symm ▸ V.property)
      simp [pointFn,hn]
  rw [hfn,map_sum]
  change _ = ∑ U : shadow r F, readRule F r l U * f U.val
  refine sum_congr rfl ?_
  intro U _
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

theorem Middle.layer_supported (h : Middle d r F Q) (ν : shadow r F → ℚ) :
    OnLayer Q r (weightedSum _ ν) := by
  intro f hf
  change ∑ U : shadow r F, ν U * f U.val = 0
  refine sum_eq_zero ?_
  intro U _
  obtain ⟨hc,B,hb,hub⟩ := mem_shadow.mp U.property
  rw [hf _ (hub.trans (h.supp _ hb)) hc,mul_zero]

theorem weightedSum_null {ν : shadow r F → ℚ}
    (hz : ∀ S : Finset α, S.card ≤ d → moment ν S = 0) :
    NullThrough d (weightedSum _ ν) := by
  intro S hs
  change ∑ U : shadow r F, ν U * incFn S U.val = 0
  rw [← hz S hs]
  exact sum_congr rfl fun U _ => by by_cases h : S ⊆ U.val <;> simp [incFn,h]

def Vanishes (r : ℕ) (F : Finset (Finset α)) (f : Finset α → ℚ) : Prop :=
  ∀ A ∈ F, A.card = r → f A = 0

variable [Fintype α]

theorem Middle.transfer_test (h : Middle d r F Q) (hf : Degree d r Q f)
    (hv : Vanishes r F f) (hl : OnLayer Q r l)
    (hk : ∀ B ∈ F, r < B.card → l (belowFn B) = 0) :
    l (mask (shadow r F) f) = 0 := by
  obtain ⟨τ,hz,he⟩ := h.extend (hl.kills hk)
  rw [mask_eval]
  refine Eq.trans ?_ (hf _ (h.layer_supported τ) (weightedSum_null hz))
  change (∑ U : shadow r F, readRule F r l U * f U.val) = ∑ U : shadow r F, τ U * f U.val
  refine sum_congr rfl ?_
  intro U _
  by_cases hu : U.val ∈ F
  · rw [hv _ hu (mem_shadow.mp U.property).1, mul_zero,mul_zero]
  · rw [he U hu]

theorem Middle.mask_closed (h : Middle d r F Q) (hf : Degree d r Q f)
    (hv : Vanishes r F f) : Degree d r Q (mask (shadow r F) f) := by
  intro l hl hz
  exact h.transfer_test hf hv hl (fun B hb hlt => below_degree (h.upper B hb hlt) l hl hz)

end VCShadow
