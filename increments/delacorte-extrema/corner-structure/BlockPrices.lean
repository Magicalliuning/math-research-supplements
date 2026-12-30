import RankedCorners
import PrimeLists

/- Price and exchange certificates. All covers, comparisons and
   block scores are integral. An exchange may change the composite
   placement as well as its optimal completion. -/
noncomputable section
namespace PrimeExchange
open Finset DelacorteSparse DelacorteRadialBound
open OMA.R_oeis_a261177_R1_H1_R1_H4_R2
open scoped Classical

variable {n : ℕ}

theorem bound_all {x : Core n → Cells n} (a : Rest n → ℤ) (b : Holes x → ℤ)
    (pr : ∀ i s, profit x i s ≤ a i + b s)
    (r : Board n) (hr : restrict r = x) :
    2*(siteScore r : ℤ) ≤ fixedPart x + 2 * ((∑ i, a i) + ∑ s, b s) := by
  subst x
  rw [decomposition]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (pay (matched r) pr) (by norm_num)) _

/-- An upper price cover for this placement and one completion which
    overtakes the entire cover after swapping two prime families.
    No optimality of the proposed completion or cover is assumed. -/
def Overtaken (x : Core n → Cells n) : Prop :=
  ∃ (a : Rest n → ℤ) (b : Holes x → ℤ), (∀ i s, profit x i s ≤ a i + b s) ∧
    ∃ r : Board n, restrict r = x ∧ ∃ i j : Label n, i < j ∧
      Peers (n*n) (i.val+1) (j.val+1) ∧
      fixedPart x + 2 * ((∑ u, a u) + ∑ s, b s) <
        2 * (siteScore r : ℤ) + (((j.val+1 : ℕ) : ℤ) - (i.val+1 : ℕ)) *
          (block (i.val+1) r - block (j.val+1) r)

/-- The very same board strictly beats every completion of x. -/
theorem overtake {x : Core n → Cells n} (h : Overtaken x) :
    ∃ (r : Board n) (i j : Label n) (p : Peers (n*n) (i.val+1) (j.val+1)),
      restrict r = x ∧ i < j ∧
      ∀ z : Board n, restrict z = x → siteScore z < siteScore (p.move r) := by
  obtain ⟨a,b,pr,r,hr,i,j,ij,p,higher⟩ := h
  refine ⟨r,i,j,p,hr,ij,?_⟩
  intro z hz
  have u := (bound_all a b pr z hz).trans_lt higher
  rw [← p.delta r] at u
  omega

theorem price_or_exchange (C : (Core n → Cells n) → Prop)
    (closed : Closed (fun q => C (restrict q))) (T : ℕ) :
    (∀ b : Board n, C (restrict b) → siteScore b ≤ T) ↔
    ∀ x : Core n → Cells n, Function.Injective x → C x → HasPrices T x ∨ Overtaken x := by
  constructor
  · intro h x hx c
    exact .inl ((has_prices hx T).mp ((restricted C T).mp h x hx c))
  intro test b good
  obtain ⟨r,hr,_,le,top⟩ := best_in_family (fun q => C (restrict q)) closed b good
  have inj : Function.Injective (restrict r) := r.injective.comp Subtype.val_injective
  rcases test (restrict r) inj hr with price|bad
  · apply le.trans
    by_contra! high
    exact (has_prices inj T).mpr price ((recover inj T).mpr
      ⟨matched r,(pair_split r T).mp high⟩)
  obtain ⟨s,i,j,p,hs,lt,beat⟩ := overtake bad
  have cs : C (restrict s) := hs.symm ▸ hr
  exact False.elim ((beat r rfl).not_ge (top _ (closed s cs i j lt p)))

def landmark (x : Core 9 → Cells 9) :=
  let c := x ⟨59,by decide⟩
  let d := x ⟨71,by decide⟩
  let e := x ⟨79,by decide⟩
  c=(0,0) ∧ ((d=(0,8) ∧ (e=(8,0) ∨ e=(8,8))) ∨ (d=(8,8) ∧ e=(0,8)))

theorem exact_nine :
    OMA.S_oeis_a261177.a 9 ≤ 298864 ↔
    ∀ x : Core 9 → Cells 9, Function.Injective x → landmark x →
      HasPrices 298864 x ∨ Overtaken x :=
  Nine.three.trans (price_or_exchange landmark Nine.closed_corner _)

end PrimeExchange
#check PrimeExchange.exact_nine
#print axioms PrimeExchange.decomposition
#print axioms PrimeExchange.overtake
#print axioms PrimeExchange.price_or_exchange
#print axioms PrimeExchange.exact_nine
