import ConePath
import SplitModThree

/-! An induced path on a positive multiple of four vertices, all with
the same neighbors outside the path, is excluded whatever that exterior is. -/
namespace OMA.S_half_connected_spanning_subgraphs.Phase
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}

theorem no_path_module (m : ℕ) (b : Fin n) (H : SimpleGraph (Fin n)) (B : Finset (Fin n)) :
    ¬IsHalfConnected (rectangle (line (4*m+3)) H univ B) :=
  reject_marker 0 b (vanishing_path m)

theorem no_module_with_zero_cone {r : ℕ} (a : Fin r) (b : Fin n)
    (G : SimpleGraph (Fin r)) (H : SimpleGraph (Fin n)) (B : Finset (Fin n))
    (h : 3 ∣ connectingCount (cone G)) :
    ¬IsHalfConnected (rectangle G H univ B) :=
  reject_marker a b h

#print axioms no_module_with_zero_cone
#print axioms no_path_module
end OMA.S_half_connected_spanning_subgraphs.Phase
