import SevenEdgeK3
import SevenEdgeKron
import SevenEdgeWitData
import SevenEdgeCertsG0
import SevenEdgeCertsG1
import SevenEdge5

/-!
Axiom and signature audit for Round 3 (`SevenEdgeK3`, `SevenEdgeKron`,
`SevenEdgeWitData`, `SevenEdgeCertsG0`, `SevenEdgeCertsG1`, `SevenEdge5`).
Every exported theorem must depend only on the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

section CheckSevenEdgeK3
open OMA.S_matching_pennies_pairwise_shared_dice.SevenEdgeK3
#check @mul_le_19329_lt
#check @secant_pow23_le
#check @wgm_secant_floorPay_le
#check @wgm_secant_floorPay_le_swap
#print axioms mul_le_19329_lt
#print axioms secant_pow23_le
#print axioms wgm_secant_floorPay_le
#print axioms wgm_secant_floorPay_le_swap
end CheckSevenEdgeK3

section CheckSevenEdgeKron
open OMA.S_matching_pennies_pairwise_shared_dice.SevenEdgeKron
#check @checkTree_sound
#print axioms checkTree_sound
end CheckSevenEdgeKron

section CheckSevenEdgeWitData
open OMA.S_matching_pennies_pairwise_shared_dice.SevenEdgeWitData
#check @checkAllG0_ok
#check @checkAllG1_ok
#print axioms checkAllG0_ok
#print axioms checkAllG1_ok
end CheckSevenEdgeWitData

section CheckSevenEdgeCerts
open OMA.S_matching_pennies_pairwise_shared_dice.SevenEdgeCertsG0
open OMA.S_matching_pennies_pairwise_shared_dice.SevenEdgeCertsG1
#check @g0OrbsRaw_sound
#check @g1OrbsRaw_sound
#print axioms g0OrbsRaw_sound
#print axioms g1OrbsRaw_sound
end CheckSevenEdgeCerts

section CheckSevenEdge5
open OMA.S_matching_pennies_pairwise_shared_dice.SevenEdge5
#check @five_eq_seven_classify
#check @peel_eval7_edge
#check @decoding_edge_le
#check @indepH_edge_le
#check @indepT_edge_le
#check @g70_floorPay_le
#check @g71_floorPay_le
#check @five_liveIn_ge_eight
#check @seven_five_pair_window_eight
#print axioms five_eq_seven_classify
#print axioms peel_eval7_edge
#print axioms decoding_edge_le
#print axioms indepH_edge_le
#print axioms indepT_edge_le
#print axioms g70_floorPay_le
#print axioms g71_floorPay_le
#print axioms five_liveIn_ge_eight
#print axioms seven_five_pair_window_eight
end CheckSevenEdge5
