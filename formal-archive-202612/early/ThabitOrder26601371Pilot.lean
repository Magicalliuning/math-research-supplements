import ThabitDyadicOrderRows

/-! Every divisor prime of the three terms at exponent 26601371 avoids dyadic
periods through 4096. Each upper-half period is checked in the Lean kernel. -/
namespace ThabitOrder26601371Pilot
open ThabitDyadicOrderRows
open ThabitMersenneOrderGap (collision)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 30000000 in
private theorem checked : block 26601371 2049 11=true := by decide +kernel

theorem no_short {j : ℕ} (pos : 0<j) (hi : j≤4096) : ¬collision 26601371 j := by
  apply from_upper_half (B:=4096) _ pos hi
  intro m lo upper
  exact no_in_block checked (by omega) (by norm_num; omega)

#print axioms no_short
end ThabitOrder26601371Pilot
