import FinitePowerTest

/-! Certified intervals in the remaining bounded range of base orders.
The constants are input guesses. The three integer inequalities per row
are all reduced by the Lean kernel. -/
namespace OMA.S_half_connected_spanning_subgraphs.PowerTable
open SimpleGraph
open scoped Classical

set_option maxRecDepth 4000
set_option maxHeartbeats 1600000

theorem base11 {k : ℕ} (hk : 11≤k) (G : SimpleGraph (Fin 11)) :
    ¬ IsHalfConnected (full G k) :=
  test2 (by decide) (by decide : 0<2^80) 55 1419
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hk G

theorem base12 {k : ℕ} (hk : 12≤k) (G : SimpleGraph (Fin 12)) :
    ¬ IsHalfConnected (full G k) :=
  test2 (by decide) (by decide : 0<2^80) 60 2838
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hk G

theorem base13 {k : ℕ} (hk : 13≤k) (G : SimpleGraph (Fin 13)) :
    ¬ IsHalfConnected (full G k) :=
  test2 (by decide) (by decide : 0<2^80) 65 5677
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hk G

theorem base14 {k : ℕ} (hk : 14≤k) (G : SimpleGraph (Fin 14)) :
    ¬ IsHalfConnected (full G k) :=
  test2 (by decide) (by decide : 0<2^80) 70 11356
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hk G

theorem base15 {k : ℕ} (hk : 15≤k) (G : SimpleGraph (Fin 15)) :
    ¬ IsHalfConnected (full G k) :=
  test2 (by decide) (by decide : 0<2^80) 75 22712
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hk G

theorem base16 {k : ℕ} (hk : 16≤k) (G : SimpleGraph (Fin 16)) :
    ¬ IsHalfConnected (full G k) :=
  test2 (by decide) (by decide : 0<2^80) 80 45425
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hk G

theorem base17 {k : ℕ} (hk : 17≤k) (G : SimpleGraph (Fin 17)) :
    ¬ IsHalfConnected (full G k) :=
  test2 (by decide) (by decide : 0<2^80) 85 90851
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hk G

theorem base18 {k : ℕ} (hk : 18≤k) (G : SimpleGraph (Fin 18)) :
    ¬ IsHalfConnected (full G k) :=
  test2 (by decide) (by decide : 0<2^80) 90 181704
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hk G

theorem base19 {k : ℕ} (hk : 19≤k) (G : SimpleGraph (Fin 19)) :
    ¬ IsHalfConnected (full G k) :=
  test2 (by decide) (by decide : 0<2^80) 95 363408
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hk G

theorem base20 {k : ℕ} (hk : 20≤k) (G : SimpleGraph (Fin 20)) :
    ¬ IsHalfConnected (full G k) :=
  test2 (by decide) (by decide : 0<2^80) 100 726817
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hk G

theorem base21 {k : ℕ} (hk : 21≤k) (G : SimpleGraph (Fin 21)) :
    ¬ IsHalfConnected (full G k) :=
  test2 (by decide) (by decide : 0<2^80) 105 1453634
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hk G

theorem base22 {k : ℕ} (hk : 22≤k) (G : SimpleGraph (Fin 22)) :
    ¬ IsHalfConnected (full G k) :=
  test2 (by decide) (by decide : 0<2^80) 110 2907269
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hk G

theorem base23 {k : ℕ} (hk : 23≤k) (G : SimpleGraph (Fin 23)) :
    ¬ IsHalfConnected (full G k) :=
  test2 (by decide) (by decide : 0<2^80) 115 5814539
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hk G

theorem base24 {k : ℕ} (hk : 24≤k) (G : SimpleGraph (Fin 24)) :
    ¬ IsHalfConnected (full G k) :=
  test2 (by decide) (by decide : 0<2^80) 120 11629079
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hk G

theorem base25 {k : ℕ} (hk : 25≤k) (G : SimpleGraph (Fin 25)) :
    ¬ IsHalfConnected (full G k) :=
  test2 (by decide) (by decide : 0<2^80) 125 23258159
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hk G

theorem large_independent {r k : ℕ} (hr : 11≤r) (hk : r≤k) (G : SimpleGraph (Fin r)) :
    ¬ IsHalfConnected (full G k) := by
  by_cases h : 26≤r
  · exact no_large_join h hk G
  have e : r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=21 ∨ r=22 ∨ r=23 ∨ r=24 ∨ r=25 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact base11 hk G
  · exact base12 hk G
  · exact base13 hk G
  · exact base14 hk G
  · exact base15 hk G
  · exact base16 hk G
  · exact base17 hk G
  · exact base18 hk G
  · exact base19 hk G
  · exact base20 hk G
  · exact base21 hk G
  · exact base22 hk G
  · exact base23 hk G
  · exact base24 hk G
  · exact base25 hk G

#print axioms large_independent
end OMA.S_half_connected_spanning_subgraphs.PowerTable
