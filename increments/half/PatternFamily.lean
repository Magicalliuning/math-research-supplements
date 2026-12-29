import MaskEntropy
import EvenResidues

/-! The failure of a statistic to determine exact connected counts
also holds for arbitrarily many residues within one common host size. -/
namespace OMA.S_half_connected_spanning_subgraphs.Masks
open SimpleGraph Stars Tests
open scoped Classical
variable {n b d k r K : ℕ} {c : Fin n → Fin 3} {f : Fin 3 → Fin n}

theorem stacked_sizes {U V : Fans n k} (hu : Fixed U d) (hv : Fixed V d)
    (T : Fans n r) (i : Fin (r+k)) :
    (stack T U i).card = (stack T V i).card := by
  obtain ⟨x|j,rfl⟩ := (finSumFinEquiv (m:=r) (n:=k)).surjective i
  · simp only [stack,Equiv.symm_apply_apply,Sum.elim_inl]
  simp only [stack,Equiv.symm_apply_apply,Sum.elim_inr,hu j,hv j]

theorem batch_sizes {U V : Fans n k} (hu : Fixed U d) (hv : Fixed V d)
    (T : Fans n r) (i : Fin (n*2*K+(r+k))) :
    (batch K c f (stack T U) i).card = (batch K c f (stack T V) i).card := by
  unfold batch atSlot
  cases (number n K (r+k)).symm i with
  | inl z => rfl
  | inr j => exact stacked_sizes hu hv T j

theorem family (k : ℕ) (hk : 1 ≤ k) :
    ∃ (N L : ℕ) (H : ℕ → SimpleGraph (Fin N)) (v : Fin L → Fin N),
    N = 3*(2*(k+1)) + (3*(2*(k+1))*2*(k+1)+k) ∧
    ∀ z, (H z).edgeSet.ncard = (H 0).edgeSet.ncard ∧
      connectingCount (H z) ≡ 2*z [MOD 2^(k+1)] ∧
      Function.Injective (message (H z) v) ∧ cost (H z) v = cost (H 0) v ∧
      ∃ e : State (H z) ≃ State (H 0), ∀ F, readout (H 0) v (e F) = readout (H z) v F := by
  let b := 2*(k+1)
  let i : Fin b := ⟨0,by unfold b;omega⟩
  let T : Fans (3*b) 0 := fun _ => ∅
  choose U hu hc using all_even (point i 0) (Multi.grid_wide 3 b) (point_right i)
    (k:=k) (d:=b) le_rfl le_rfl (by unfold b;omega) (by unfold b;omega) T (fun j => Fin.elim0 j)
  let H := fun z => assembled (k+1) (Multi.grid 3 b) (point i) T (U z)
  refine ⟨_,_,H,tip (3*b) _,by simp [b],?_⟩
  intro z
  have hh := batch_sizes (K:=k+1) (c:=Multi.grid 3 b) (f:=point i) (hu z) (hu 0) T
  exact ⟨same_total _ _ _ _ (hu z) (hu 0),hc z,recovery _,
    same_charge _ hh,transport _ hh⟩

#check family
#print axioms family
end OMA.S_half_connected_spanning_subgraphs.Masks
