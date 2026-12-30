import K3WGM
import SixEdgeBern
import SixEdgePoly
import SixEdge
import OddConnected

/-!
Axiom and signature audit for Round 2 (`K3WGM`, `SixEdgeBern`, `SixEdgePoly`, `SixEdgeBase`,
`SixEdgeFive`, `SixEdge`, `OddConnected`).
Every exported theorem must depend only on the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

section CheckK3WGM
open OMA.S_matching_pennies_pairwise_shared_dice.K3WGM
#check @pairBias_gt_half
#check @pair_log_le
#check @k3_log_le
#check @mul_le_188_lt
#check @wgm_dom_floorPay_le
#print axioms pairBias_gt_half
#print axioms k3_log_le
#print axioms mul_le_188_lt
#print axioms wgm_dom_floorPay_le
end CheckK3WGM

section CheckSixEdgePoly
open OMA.S_matching_pennies_pairwise_shared_dice.SixEdgePoly
#check @c5c_0212_bound
#check @c5c_and_bound
#check @bowtie_and_bound
#print axioms c5c_0212_bound
#print axioms c5c_and_bound
#print axioms bowtie_and_bound
end CheckSixEdgePoly

section CheckSixEdge
open OMA.S_matching_pennies_pairwise_shared_dice.SixEdge
#check @DomK3_floorPay_le
#check @pairBias_lt_511
#check @five_eq_six_classify
#check @bowtie_nc_domK3
#check @c5c_nc_domK3
#check @five_liveIn_ge_seven
#check @seven_eq_seven_classify
#check @c7_floorPay_lt
#check @c3c4_floorPay_le
#check @seven_counter_edges_ge_eight
#check @seven_five_pair_window_seven
#print axioms DomK3_floorPay_le
#print axioms pairBias_lt_511
#print axioms five_eq_six_classify
#print axioms bowtie_nc_domK3
#print axioms c5c_nc_domK3
#print axioms five_liveIn_ge_seven
#print axioms seven_eq_seven_classify
#print axioms c7_floorPay_lt
#print axioms c3c4_floorPay_le
#print axioms seven_counter_edges_ge_eight
#print axioms seven_five_pair_window_seven
end CheckSixEdge

section CheckOddConnected
open OMA.S_matching_pennies_pairwise_shared_dice.OddConnected
#check @equalize_many
#check @even_comp_peel
#check @hall_eq_peel
#check @five_connected
#check @five_strict_hall
#check @seven_even_comp_is_two
#check @seven_strict_hall_ge_two
#check @terminal_no_size_two_comp
#check @seven_terminal_connected
#print axioms equalize_many
#print axioms even_comp_peel
#print axioms hall_eq_peel
#print axioms five_connected
#print axioms five_strict_hall
#print axioms seven_even_comp_is_two
#print axioms seven_strict_hall_ge_two
#print axioms terminal_no_size_two_comp
#print axioms seven_terminal_connected
end CheckOddConnected
