import ThabitGridProduct

/-! Test the small-order alternative at an exponent on the continuous search boundary. -/
namespace ThabitGridAt160228
open ThabitLogarithmicEscape (product)
open ThabitMersenneOrderGap (collision)
open ThabitIntervalSieve (Triple)
open ArithmeticFunction

private abbrev M := product 160228

set_option maxRecDepth 80000 in
set_option maxHeartbeats 100000000 in
set_option exponentiation.threshold 400000 in
private theorem checked : M.Coprime (ThabitGridProduct.residue M 566 10) := by decide +kernel

theorem no_short {j : ℕ} (pos : 0 < j) (le : j ≤ 320488) : ¬collision 160228 j :=
  ThabitOrderGrid.no_short (ThabitGridProduct.free (n:=160228) (L:=566) (h:=10) (by decide) (dvd_refl _) checked) pos (by norm_num; omega)

theorem criterion : Triple 160228 ↔ ThabitSmoothDivisorSums.Smooth (sigma 1 (product 160228)) := by
  rw [ThabitMersenneOrderGap.criterion (by decide : 73≤160228)]
  exact ⟨And.left,fun s => ⟨s,fun _ p l => no_short p (by omega)⟩⟩

#print axioms no_short
#print axioms criterion
end ThabitGridAt160228
