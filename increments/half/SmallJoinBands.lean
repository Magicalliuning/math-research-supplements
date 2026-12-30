import CutBands

/-! The estimates for orders four through ten use the old-vertex cut bound.
The order-four case with four new vertices is kept separate. -/
namespace OMA.S_half_connected_spanning_subgraphs.PowerTable
open SimpleGraph
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem base4 {k : ℕ} (hk : 5≤k) (G : SimpleGraph (Fin 4)) :
    ¬ IsHalfConnected (full G k) :=
  test3 (by decide) (by decide : 0<2^80) 5 7 10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hk G

theorem base5 {k : ℕ} (hk : 5≤k) (G : SimpleGraph (Fin 5)) :
    ¬ IsHalfConnected (full G k) :=
  test3 (by decide) (by decide : 0<2^80) 7 12 21
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hk G

theorem base6 {k : ℕ} (hk : 6≤k) (G : SimpleGraph (Fin 6)) :
    ¬ IsHalfConnected (full G k) :=
  test3 (by decide) (by decide : 0<2^80) 10 25 44
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hk G

theorem base7 {k : ℕ} (hk : 7≤k) (G : SimpleGraph (Fin 7)) :
    ¬ IsHalfConnected (full G k) :=
  test3 (by decide) (by decide : 0<2^80) 14 30 88
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hk G

theorem base8 {k : ℕ} (hk : 8≤k) (G : SimpleGraph (Fin 8)) :
    ¬ IsHalfConnected (full G k) :=
  test3 (by decide) (by decide : 0<2^80) 16 36 177
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hk G

theorem base9 {k : ℕ} (hk : 9≤k) (G : SimpleGraph (Fin 9)) :
    ¬ IsHalfConnected (full G k) :=
  test3 (by decide) (by decide : 0<2^80) 18 40 354
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hk G

theorem base10 {k : ℕ} (hk : 10≤k) (G : SimpleGraph (Fin 10)) :
    ¬ IsHalfConnected (full G k) :=
  test3 (by decide) (by decide : 0<2^80) 20 44 709
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hk G

#print axioms base4
#print axioms base5
#print axioms base6
#print axioms base7
#print axioms base8
#print axioms base9
#print axioms base10
end OMA.S_half_connected_spanning_subgraphs.PowerTable
