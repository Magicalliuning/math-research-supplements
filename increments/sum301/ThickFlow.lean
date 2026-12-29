import Narrow
import Intervals

/-!
# Full growth of complete families of failed descents

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
The idea of requiring many descendants of a stuck value is related
to the A303462 argument of Liuning Peng with OpenAI Codex:
https://github.com/Magicalliuning/math-research-supplements/blob/ba4ae7867d26322d83a58e10821c0294d857f403/increments/erase303/Thick.lean
We work in a prefix-closed dictionary, allow zero as the first
appended digit, and assume only the power-scale growth condition.
-/

namespace Sum301
open OMA.R_oeis_a301743_R1_H2_R1_H2_R1
open scoped Classical

def Rich (P : ℕ → Prop) (t x : ℕ) : Prop :=
  Stuck P x ∧ ∀ z < 10^t, P (10^t*x+z)

theorem charge_incomplete (P : ℕ → Prop) (closed : ∀ x, P x → P (x/10))
    (n t : ℕ) :
    (levels P (n+t)).card + (levels (Stuck P) n).card ≤
      10^t*(levels P n).card + (levels (Rich P t) n).card := by
  let W := 10^t
  have hw : 0 < W := by unfold W; positivity
  let U := levels P n ×ˢ Finset.range W
  let V := U.filter fun z => P (W*z.1+z.2)
  have miss : levels (Stuck P) n ⊆ (U \ V).image Prod.fst ∪ levels (Rich P t) n := by
    intro x hx
    obtain ⟨lt,st⟩ := Finset.mem_filter.mp hx
    by_cases all : ∀ d < W, P (W*x+d)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨lt,st,all⟩)
    obtain ⟨k,hs⟩ := st
    push Not at all
    obtain ⟨d,hd,bad⟩ := all
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x,d),Finset.mem_sdiff.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨lt,hs.1⟩,Finset.mem_range.mpr hd⟩,
        fun h => bad (Finset.mem_filter.mp h).2⟩,rfl⟩)
  have found : levels P (n+t) ⊆ V.image (fun z => W*z.1+z.2) := by
    intro x hx
    obtain ⟨hr,hp⟩ := Finset.mem_filter.mp hx
    have e : W*(x/W)+x%W=x := by rw [Nat.add_comm,Nat.mod_add_div]
    have hq : x/W < 10^n := (Nat.div_lt_iff_lt_mul hw).mpr (by
      unfold W; rw [← pow_add]; exact Finset.mem_range.mp hr)
    refine Finset.mem_image.mpr ⟨(x/W,x%W), Finset.mem_filter.mpr ⟨?_,?_⟩,e⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hq,strip P closed hp t⟩, Finset.mem_range.mpr (Nat.mod_lt x hw)⟩
    · change P (W*(x/W)+x%W)
      rwa [e]
  have h1 := (Finset.card_le_card miss).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le le_rfl))
  have h2 := (Finset.card_le_card found).trans Finset.card_image_le
  have h3 := Finset.card_sdiff_add_card_eq_card (show V ⊆ U from Finset.filter_subset _ _)
  have eq : U.card = 10^t*(levels P n).card := by
    unfold U W;rw [Finset.card_product,Finset.card_range,Nat.mul_comm]
  omega

/-- Combine one copy of the missing-block estimate with the remaining
copies of the elementary capacity estimate. -/
theorem combine_bounds (X Y Z A R W F G L : ℕ)
    (hw : 0 < W) (hf : 0 < F) (hg : 0 < G) (large : L ≤ G)
    (cap : Y ≤ W*X) (missing : Y ≤ (W-1)*X+L*A) (children : Z+A ≤ F*Y+R) :
    G*Z ≤ (W*F*G-1)*X+G*R := by
  have small := Nat.mul_le_mul_right A large
  have bound := Nat.mul_le_mul_left (G*F-1) cap
  have c := Nat.mul_le_mul_left G children
  rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc G F Y] at c
  have aux (b a : ℕ) (hb : 0<b) : (b-1)*a + a = b*a := by
    rw [←Nat.succ_mul,show (b-1).succ=b by omega]
  have h1 := aux W X hw
  have h2 := aux (G*F) Y (by positivity)
  have h3 := aux (G*F) (W*X) (by positivity)
  have h4 := aux (W*F*G) X (by positivity)
  have h5 : G*F*(W*X) = W*F*G*X := by ring
  omega

theorem rich_growth {P : ℕ → Prop} (closed : ∀ x, P x → P (x/10))
    (full : FullGrowth P) (p : ℕ) (absent : ∀ x, P x → ∀ n : ℕ, x/10^n ≠ p)
    (t : ℕ) : FullGrowth (Rich P t) := by
  let k := p+1
  let W := 10^k
  let L := k*W*9
  have hp : p < W := lt_trans (Nat.lt_succ_self p) (Nat.lt_pow_self (by decide))
  apply propagate full
  intro K
  let h := K+L+2
  let b := 10^(k+t+h)
  have big : L ≤ 10^h := (show L ≤ h by unfold h;omega).trans (Nat.lt_pow_self (by decide)).le
  have hb : k+t+h < b := Nat.lt_pow_self (by decide)
  refine ⟨b,by unfold h at hb;omega,by unfold h at hb;omega,10^h,?_⟩
  intro j
  let n := (k+t+h)*j
  have base : b^j = 10^n := (pow_mul _ _ _).symm
  have next : b^(j+1) = 10^(n+k+t+h) := by
    rw [pow_succ,base,show b=10^(k+t+h) from rfl,←pow_add]
    congr 1;omega
  have hit := missing_block P n k p hp (fun x hx => absent x hx n)
  let B := (levels P (n+k)).filter (fun y => ∃ d, y < 10^(d+1) ∧ ¬ P (y%10^d))
  have sub : B ⊆ below (Loss P) (10^(n+k)) := by
    intro x hx
    simp only [B,levels,Finset.mem_filter] at hx
    exact Finset.mem_filter.mpr ⟨hx.1.1,hx.1.2,hx.2⟩
  have ym : (levels P (n+k)).card ≤ (W-1)*(levels P n).card +
      L*(levels (Stuck P) (n+k)).card := by
    unfold L
    rw [Nat.mul_assoc (k*W) 9]
    exact hit.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
      ((Finset.card_le_card sub).trans (count_stuck P _))) _)
  have raw := combine_bounds _ _ _ _ _ W (10^t) (10^h) L
    (by unfold W;positivity) (by positivity) (by positivity) big
    (capacity P closed n k) ym (charge_incomplete P closed (n+k) t)
  have wide : W*10^t*10^h=b := by unfold W b;rw [←pow_add,←pow_add]
  rw [wide] at raw
  have enlarge : levels (Rich P t) (n+k) ⊆ below (Rich P t) (10^(n+k+t+h)) := by
    intro x hx
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp h1).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))),h2⟩
  rw [next,base]
  exact (capacity P closed (n+k+t) h).trans (raw.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.card_le_card enlarge)) _))

end Sum301
