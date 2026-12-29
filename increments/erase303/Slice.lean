import Scale
/-!
# One chosen suffix class at an explicit decimal cutoff
Liuning Peng (Magicalliuning), with OpenAI Codex.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-- All the suffix classes are witnessed by a common left part.
The width bound is on value, not on the time of first occurrence. -/
theorem simultaneous {m : ℕ} (hm : 0 < m) (miss : ∀ i, 1 ≤ i → a i ≠ m)
    {h : ℕ} (large : 2*rate (guardWidth m) ≤ h) :
    ∃ x, 0 < x ∧ x < 10^(scale h) ∧ Stuck x ∧ InImage x ∧
      ∀ w : ℕ, 10^h ≤ w → w < 10^(h+1) →
        10^(h+1)*x+w ∈ stuckAt (horizon h) := by
  obtain ⟨n,small,x,hx⟩ := root_at_scale hm miss large
  obtain ⟨xs,xt⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hx).1
  have xp : 0 < x := by
    obtain ⟨d,lo,_⟩ := xt
    exact lt_of_lt_of_le (by positivity) lo
  obtain ⟨xlt,xv⟩ := Finset.mem_filter.mp xs
  refine ⟨x,xp,(Finset.mem_range.mp xlt).trans_le (Nat.pow_le_pow_right (by decide) small.le),
    xt,xv.resolve_left xp.ne',?_⟩
  intro w wl wu
  have e := full_interval hx w wl wu
  obtain ⟨lev,fail⟩ := Finset.mem_filter.mp e
  obtain ⟨bound,yes⟩ := Finset.mem_filter.mp lev
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,yes⟩,fail⟩
  exact (Finset.mem_range.mp bound).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold horizon;omega))

/-- Even a nondecimal modulus can be chosen. -/
theorem every_class {m : ℕ} (hm : 0 < m) (miss : ∀ i, 1 ≤ i → a i ≠ m)
    {h : ℕ} (large : 2*rate (guardWidth m) ≤ h)
    (q r : ℕ) (cap : q ≤ 9*10^h) (small : r < q) :
    ∃ y, 10^(h+1) ≤ y ∧ y < 10^(horizon h) ∧
      y%q = r ∧ InImage y ∧ Stuck y := by
  obtain ⟨x,pos,_,_,_,all⟩ := simultaneous hm miss large
  let base := 10^(h+1)*x+10^h
  let a := q+r-base%q
  let w := 10^h + a%q
  have qp : 0 < q := by omega
  have bq := Nat.mod_lt base qp
  have aq := Nat.mod_lt a qp
  have up : w < 10^(h+1) := by unfold w;rw [pow_succ];omega
  have lo : 10^(h+1) ≤ 10^(h+1)*x+w :=
    (Nat.le_mul_of_pos_right _ pos).trans (Nat.le_add_right _ _)
  have eq : (10^(h+1)*x+w)%q = r := by
    have m₁ : base ≡ base%q [MOD q] := (Nat.mod_mod _ _).symm
    have m₂ : a%q ≡ a [MOD q] := Nat.mod_mod _ _
    have e := m₁.add m₂
    rw [show base%q+a = r+q by unfold a;omega] at e
    change (base+a%q)%q = (r+q)%q at e
    rw [show 10^(h+1)*x+w = base+a%q by unfold w base;omega,
        e,Nat.add_mod_right,Nat.mod_eq_of_lt small]
  obtain ⟨xs,fail⟩ := Finset.mem_filter.mp (all w (by unfold w;omega) up)
  obtain ⟨less,hx⟩ := Finset.mem_filter.mp xs
  have nonzero := lt_of_lt_of_le (by positivity) lo
  exact ⟨_,lo,Finset.mem_range.mp less,eq,hx.resolve_left nonzero.ne',fail⟩

/-- One class per scale, with no uniformity requirement on the modulus
or the residue. Only arbitrarily large h are required. -/
theorem one_class_iff : H2 ↔
    ∀ H : ℕ, ∃ h ≥ H, ∃ q ≤ 9*10^h, ∃ r < q, ∀ y,
      10^(h+1) ≤ y → y < 10^(horizon h) → y%q=r → InImage y → ¬ Stuck y := by
  constructor
  · intro full H
    refine ⟨H,le_rfl,10^H,by omega,0,by positivity,?_⟩
    intro y _ _ _ _
    rintro ⟨d,lower,_,nz,bad⟩
    obtain ⟨_|i,hi,e⟩ := full _ nz
    · omega
    have r := Nat.mod_lt y (show 0 < 10^d by positivity)
    exact bad _ (r.trans_le lower) (Nat.mod_eq_of_lt r) (.inr ⟨i,e⟩)
  · intro test
    by_contra h
    unfold H2 at h
    push Not at h
    obtain ⟨m,hm,miss⟩ := h
    obtain ⟨n,big,q,cap,r,sm,t⟩ := test (2*rate (guardWidth m))
    obtain ⟨y,lo,hi,rem,occ,st⟩ := every_class hm miss big q r cap sm
    exact t y lo hi rem occ st
end
end Suffix303
#print axioms Suffix303.simultaneous
#print axioms Suffix303.every_class
#print axioms Suffix303.one_class_iff
