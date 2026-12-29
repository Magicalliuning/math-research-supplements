import Assembly
import Anchor
import Mathlib.Order.Lattice.Nat

/-! The parameter k counts the unshared vertices of H. The anchor and
the two copies always have disjoint edge sets when H is terminal-edge free. -/
namespace OMA.S_half_connected_spanning_subgraphs.Join
variable {k : ℕ}

def doubleGraph (H : Piece k) : Piece (3+k+k) := glueTwo (glueTwo (k:=3) anchor H) H

def NormHit (H : Piece k) : Prop := 17 * Y H ^ 2 = 16 * T H ^ 2 + 4 * B H ^ 2

theorem exact_double (H : Piece k) (hf : Free H) :
    IsHalfConnected (doubleGraph H) ↔ NormHit H := by
  obtain ⟨ht,hy,hb⟩ := glue_counts (k:=3) anchor H hf
  obtain ⟨ha,hu,hv⟩ := anchor_counts
  change T (k:=3) anchor = 128 at ha
  change Y (k:=3) anchor = 68 at hu
  change B (k:=3) anchor = 16 at hv
  unfold doubleGraph NormHit
  rw [glue_iff _ _ hf, ht, hy, hb, ha, hu, hv]
  constructor <;> intro he <;> linarith only [he]

theorem unbounded_double
    (h : ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ ∃ H : Piece k, Free H ∧ NormHit H) :
    {n : ℕ | ∃ G : SimpleGraph (Fin n), IsHalfConnected G}.Infinite := by
  intro hfin
  obtain ⟨M,hM⟩ := hfin.bddAbove
  obtain ⟨k,hk,H,hf,he⟩ := h M
  have hle : 3+k+k+2 ≤ M := hM (show 3+k+k+2 ∈
      {n : ℕ | ∃ G : SimpleGraph (Fin n), IsHalfConnected G} from
        ⟨doubleGraph H, (exact_double H hf).mpr he⟩)
  omega

#print axioms exact_double
#print axioms unbounded_double
end OMA.S_half_connected_spanning_subgraphs.Join
