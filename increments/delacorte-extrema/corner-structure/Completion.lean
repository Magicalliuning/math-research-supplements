import BoardCost

/- Price equalities for record completions, and directed return costs
   in the residual assignment. The return-path estimate is also used in
   Cameron-Lyons' assignment search for A261177. -/
noncomputable section
namespace Completion
open Finset DelacorteSparse DelacorteRadialBound PrimeExchange
open scoped Classical
variable {n : ℕ}

def edge (x : Board n) (i j : Rest n) := profit (restrict x) i (matched x j)

theorem free_permutation (x z : Board n) (e : restrict z = restrict x) :
    ∃ f : Equiv.Perm (Rest n), ∀ i : Rest n, z i.val = x (f i).val := by
  let g := z.trans x.symm
  have fixed (i : Core n) : g i.val = i.val := by
    have h : z i.val = x i.val := congrFun e i
    simp [g,h]
  have law (i : Label n) : ¬composite i ↔ ¬composite (g i) := by
    constructor
    · intro hi b
      exact hi ((g.injective (fixed ⟨g i,b⟩)) ▸ b)
    intro hi b
    exact hi ((fixed ⟨i,b⟩).symm ▸ b)
  let f := Equiv.subtypeEquiv (p:=fun i => ¬composite i)
    (q:=fun i => ¬composite i) g law
  exact ⟨f,fun i => (x.apply_symm_apply (z i.val)).symm⟩

theorem loss {x z : Board n} (e : restrict z = restrict x) (f : Equiv.Perm (Rest n))
    (h : ∀ i : Rest n, z i.val = x (f i).val) :
    (siteScore x : ℤ) - siteScore z = ∑ i, (edge x i i - edge x i (f i)) := by
  have u (i : Rest n) : profit (restrict z) i (matched z i) = edge x i (f i) := by
    change (∑ j : Core n, (W _ _ - 1) * D (z i.val) (restrict z j)) = _
    rw [h,e]; rfl
  have delta := decomposition z
  simp only [u,e] at delta
  rw [sum_sub_distrib]
  have start : 2*(siteScore x : ℤ) = fixedPart (restrict x) + 2 * ∑ i, edge x i i := decomposition x
  omega

variable {P : Type} [Fintype P]

def ExactPrices (w : P → P → ℤ) (good : P → P → Prop)
    (sc : ℤ) (a b : P → ℤ) : Prop :=
  0 < sc ∧ (∀ i, good i i) ∧ ∀ i j,
    sc * w i j ≤ a i + b j ∧ (sc * w i j = a i + b j ↔ good i j)

theorem gap {w : P → P → ℤ} {good : P → P → Prop}
    {sc : ℤ} {a b : P → ℤ} (price : ExactPrices w good sc a b) (f : Equiv.Perm P) :
    0 ≤ (∑ i, (w i i - w i (f i))) ∧
    ((∑ i, (w i i - w i (f i))) = 0 ↔ ∀ i, good i (f i)) := by
  obtain ⟨pos,diag,cov⟩ := price
  let r (i : P) := a i + b (f i) - sc * w i (f i)
  have nn (i : P) : 0 ≤ r i := sub_nonneg.mpr (cov i (f i)).1
  have tight (i) : sc * w i i = a i + b i := (cov i i).2.mpr (diag i)
  have eq : sc * (∑ i, (w i i - w i (f i))) = ∑ i, r i := by
    simp only [mul_sum,mul_sub,tight,r,sum_sub_distrib,sum_add_distrib,Equiv.sum_comp f b]
  have z : ∀ i, r i = 0 ↔ good i (f i) := by
    intro i;rw [← (cov i (f i)).2]
    unfold r; omega
  constructor
  · have h := sum_nonneg (s:=univ) (fun i _ => nn i)
    rw [← eq] at h
    exact nonneg_of_mul_nonneg_right h pos
  constructor
  · intro h i
    have le := single_le_sum (f:=r) (fun k _ => nn k) (mem_univ i)
    rw [← eq,h,mul_zero] at le
    exact (z i).mp (le_antisymm le (nn i))
  intro h
  have u := sum_eq_zero (s:=univ) (f:=r) (fun i _ => (z i).mpr (h i))
  rw [← eq] at u
  exact (mul_eq_zero.mp u).resolve_left pos.ne'

theorem maximum {x : Board n} {good : Rest n → Rest n → Prop}
    {sc : ℤ} {a b : Rest n → ℤ} (price : ExactPrices (edge x) good sc a b)
    (z : Board n) (e : restrict z = restrict x) :
    siteScore z ≤ siteScore x ∧
    (siteScore z = siteScore x ↔ ∀ i : Rest n, ∃ j : Rest n, good i j ∧ z i.val = x j.val) := by
  obtain ⟨f,h⟩ := free_permutation x z e
  have diff := loss e f h
  obtain ⟨nn,eq⟩ := gap price f
  rw [← diff] at nn eq
  refine ⟨by omega,?_⟩
  constructor
  · intro hit i
    exact ⟨f i,eq.mp (by omega) i,h i⟩
  intro goodf
  have t : ∀ i, good i (f i) := by
    intro i
    obtain ⟨j,hj,e⟩ := goodf i
    have id : f i = j := Subtype.ext (x.injective ((h i).symm.trans e))
    exact id.symm ▸ hj
  have y := eq.mpr t
  omega

/-- One column of the directed shortest-path matrix suffices to bound an edge. -/
theorem return_cost (w : P → P → ℤ) (D : P → ℤ) (f : Equiv.Perm P)
    (i : P) (zero : D i = 0) (step : ∀ j k, D j ≤ w j j - w j k + D k) :
    w i i - w i (f i) + D (f i) ≤ ∑ j, (w j j - w j (f j)) := by
  have nn (j : P) : 0 ≤ w j j - w j (f j) + D (f j) - D j :=
    sub_nonneg.mpr (step j _)
  have s := single_le_sum (f:=fun j => w j j - w j (f j) + D (f j) - D j)
    (fun j _ => nn j) (mem_univ i)
  rw [zero,sub_zero,sum_sub_distrib,sum_add_distrib,Equiv.sum_comp f D,add_sub_cancel_right] at s
  exact s

end Completion
#print axioms Completion.free_permutation
#print axioms Completion.maximum
#print axioms Completion.return_cost
