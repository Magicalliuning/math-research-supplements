import ThabitMersenneOrderGap
import ThabitPrefix159298

/-! A composite triple passes every Mersenne collision test up to the necessary
quadratic cutoff. -/
namespace ThabitQuadraticOrderEscape
open ThabitLogarithmicEscape (product)
open ThabitMersenneOrderGap (collision)
open ThabitIntervalSieve (Triple)
open ArithmeticFunction

private def check (j : ℕ) : Bool := decide ((product 187).Coprime (2^j-1))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem table : (List.range 17298).all (fun i => check (i+1))=true := by decide +kernel

theorem no_hit {j : ℕ} (pos : 0 < j) (high : j ≤ 17298) : ¬collision 187 j := by
  rintro ⟨p,prime,dv,ret⟩
  have h := List.all_eq_true.mp table (j-1) (List.mem_range.mpr (by omega))
  rw [show j-1+1=j by omega] at h
  have cop := of_decide_eq_true h
  change (product 187).gcd (2^j-1)=1 at cop
  exact prime.not_dvd_one (cop ▸ Nat.dvd_gcd dv ret.symm.dvd')

theorem escape : (¬Triple 187) ∧ (¬ThabitSmoothDivisorSums.Smooth (sigma 1 (product 187))) ∧
    ∀ j, 0 < j → 2*j ≤ (187-1)^2 → ¬collision 187 j := by
  have comp : ¬Triple 187 := fun h => by have := ThabitPrefix159298.witness_gt_159298 (n:=187) (by decide) h; omega
  refine ⟨comp,?_,fun j hpos h => no_hit hpos (by norm_num at h; omega)⟩
  intro s
  obtain ⟨j,hp,le,c⟩ := ThabitMersenneOrderGap.short_of_smooth_composite (n:=187) (by decide) s comp
  exact no_hit hp (by omega) c

#print axioms escape
end ThabitQuadraticOrderEscape
