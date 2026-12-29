import PartitionColors

/-! Dividing the integral-color identity by the number of colors modulo
its square extracts the connected count. -/
namespace OMA.S_half_connected_spanning_subgraphs.Colors
open SimpleGraph Finset
open scoped Classical
variable {n q : ℕ} {G : SimpleGraph (Fin n)}

theorem component_one (G : SimpleGraph (Fin n)) :
    components G = 1 ↔ G.Connected := by
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  unfold components
  rw [Nat.card_eq_fintype_card,Fintype.card_eq_one_iff]
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨i⟩ := ConnectedComponent.ind (β:=fun _ => Nonempty (Fin n)) (fun i => ⟨i⟩) z
    exact (connected_iff_exists_forall_reachable G).mpr ⟨i,fun j =>
      ConnectedComponent.exact ((h (G.connectedComponentMk i)).trans (h (G.connectedComponentMk j)).symm)⟩
  intro hc
  obtain ⟨i⟩ := hc.nonempty
  exact ⟨G.connectedComponentMk i,fun z => ConnectedComponent.ind
    (β:=fun w => w=G.connectedComponentMk i) (fun j => ConnectedComponent.sound (hc j i)) z⟩

lemma sum_mod {ι : Type} {f g : ι → ℕ} (s : Finset ι) (he : ∀ i, f i ≡ g i [MOD q]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [MOD q] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert i t hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (he i).add ih

lemma small_residue (q : ℕ) (r : Fin n) (F : SimpleGraph (Fin n)) :
    q^components F ≡ (if F.Connected then q*1 else q*0) [MOD q*q] := by
  split
  next h => rw [(component_one F).mpr h,pow_one,mul_one]
  next h =>
    rw [mul_zero,Nat.modEq_zero_iff_dvd,← sq]
    have he := mt (component_one F).mp h
    let : Nonempty F.ConnectedComponent := ⟨F.connectedComponentMk r⟩
    have hp : 0 < components F := Nat.card_pos
    exact pow_dvd_pow _ (by omega)

theorem residue (r : Fin n) (G : SimpleGraph (Fin n)) (q : ℕ) :
    connectingCount G ≡
      ∑ p : Partition n, q.descFactorial (blocks p-1) * 2^internal G p [MOD q+1] := by
  have h := sum_mod (Set.toFinset {F | F ≤ G}) (small_residue (q+1) r)
  have f : (∑ F ∈ Set.toFinset {A | A ≤ G},
      if F.Connected then (q+1)*1 else (q+1)*0) = (q+1)*connectingCount G := by
    have he : (∑ F ∈ Set.toFinset {A | A ≤ G}, if F.Connected then (1:ℕ) else 0) =
        connectingCount G := by
      unfold connectingCount
      rw [sum_boole,Nat.cast_id,Set.ncard_eq_toFinset_card']
      apply congrArg Finset.card
      ext F
      simp only [Set.mem_toFinset,Set.mem_ofPred_eq,mem_filter]
    rw [← he,mul_sum]
    apply sum_congr rfl
    intro F _
    split <;> rfl
  have g :
      (∑ p : Partition n, (q+1).descFactorial (blocks p) * 2^internal G p) =
      (q+1) * (∑ p : Partition n, q.descFactorial (blocks p-1) * 2^internal G p) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    have hpos := pos_blocks p r
    have he : (q+1).descFactorial (blocks p) = (q+1)*q.descFactorial (blocks p-1) := by
      have := Nat.succ_descFactorial_succ q (blocks p-1)
      rwa [Nat.sub_add_cancel hpos] at this
    rw [he,mul_assoc]
  rw [f,potts,g] at h
  exact Nat.ModEq.mul_left_cancel' (by omega : q+1 ≠ 0) h.symm

#print axioms component_one
#print axioms residue
end OMA.S_half_connected_spanning_subgraphs.Colors
