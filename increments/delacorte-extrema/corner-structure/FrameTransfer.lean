import Transfer
namespace DelacorteRadialBound.Nine
open Finset

/-- A common cutoff on the three frames works for every threshold
    above the record, including a priori upper bounds. -/
theorem bound_by_corners {T : ℕ} (record : 298864 ≤ T) :
    OMA.S_oeis_a261177.a 9 ≤ T ↔
      ∀ q : Layout, allCorner q → siteScore q ≤ T := by
  constructor
  · intro cap q _
    let σ : Equiv.Perm (Cell 9) := q.symm.trans finProdFinEquiv.symm
    have e : siteScore q = OMA.S_oeis_a261177.val 9 (fun p => (finProdFinEquiv (σ p)).val+1) := by
      simp only [siteScore,σ,Equiv.trans_apply,Equiv.apply_symm_apply]
    rw [e]
    exact le_trans (le_sup (f:=fun σ : Equiv.Perm (Cell 9) =>
      OMA.S_oeis_a261177.val 9 (fun p => (finProdFinEquiv (σ p)).val+1)) (mem_univ σ)) cap
  intro cap
  apply Finset.sup_le
  intro σ _
  let q : Layout := (σ.trans finProdFinEquiv).symm
  change siteScore q ≤ T
  by_contra! bad
  obtain ⟨h,_,eq,ok⟩ := corner_representative q (record.trans_lt bad)
  exact bad.not_ge (eq ▸ cap (q.trans h) ok)

end DelacorteRadialBound.Nine
#print axioms DelacorteRadialBound.Nine.bound_by_corners
