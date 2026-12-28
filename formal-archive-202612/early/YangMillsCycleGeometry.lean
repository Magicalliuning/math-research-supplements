import YangMillsLeafActivity

namespace YangMillsCycle
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsReplica YangMillsPlaquette YangMillsCut YangMillsResponse YangMillsLeafActivity
open MeasureTheory Filter Set
open scoped Topology Pointwise BigOperators
noncomputable section
variable {g : GaugeGroup}

/-- A compact identity component is covered by a bounded number of factors
from any open neighborhood of the identity, even when the full group is disconnected. -/
theorem bounded_words {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {W : Set G} (wo : IsOpen W) (w1 : 1 ∈ W) :
    ∃ K : ℕ, 0 < K ∧ connectedComponent (1:G) ⊆ W ^ K := by
  let V := W ∩ (fun x : G => x⁻¹) ⁻¹' W
  have vo : IsOpen V := wo.inter (wo.preimage continuous_inv)
  have v1 : (1:G) ∈ V := ⟨w1,by simpa using w1⟩
  have vi {x : G} (h : x ∈ V) : x⁻¹ ∈ V := ⟨h.2, by change (x⁻¹)⁻¹ ∈ W; simpa using h.1⟩
  have vsi (n : ℕ) {x : G} (h : x ∈ V^n) : x⁻¹ ∈ V^n := by
    induction n generalizing x with
    | zero => simpa using h
    | succ k ih =>
      rw [pow_succ] at h
      obtain ⟨a,ha,b,hb,rfl⟩ := h
      rw [mul_inv_rev,pow_succ']
      exact Set.mul_mem_mul (vi hb) (ih ha)
  let H : Subgroup G := {
    carrier := {x | ∃ n : ℕ, x ∈ V^n}
    one_mem' := ⟨1,by simpa using v1⟩
    mul_mem' := by rintro x y ⟨k,hk⟩ ⟨j,hj⟩; exact ⟨k+j,by rw [pow_add]; exact Set.mul_mem_mul hk hj⟩
    inv_mem' := by rintro x ⟨n,hn⟩; exact ⟨n,vsi n hn⟩ }
  have vh : V ⊆ (H : Set G) := fun x hx => ⟨1,by simpa using hx⟩
  let O : OpenSubgroup G := ⟨H,H.isOpen_of_mem_nhds (mem_of_superset (vo.mem_nhds v1) vh)⟩
  have hsub := O.isClopen.connectedComponent_subset O.one_mem
  have ho (i : ℕ) : IsOpen (V^(i+1)) := by rw [pow_succ]; exact vo.mul_left
  have hi : connectedComponent (1:G) ⊆ ⋃ i : ℕ, V^(i+1) := by
    intro x hx
    obtain ⟨k,hk⟩ := hsub hx
    exact Set.mem_iUnion.mpr ⟨k,Set.pow_subset_pow_right v1 (Nat.le_succ k) hk⟩
  have hm : Monotone (fun i : ℕ => V^(i+1)) := fun i j hij =>
    Set.pow_subset_pow_right v1 (Nat.succ_le_succ hij)
  obtain ⟨i,hh⟩ := isClosed_connectedComponent.isCompact.elim_directed_cover _ ho hi hm.directed_le
  exact ⟨i+1, Nat.succ_pos _, hh.trans (Set.pow_subset_pow_left Set.inter_subset_left)⟩

/-- Squared movement over a word is controlled by the square of its length.
The hypothesis on distances is satisfied by every orbit of an isometric action. -/
theorem word_displacement {G E : Type*} [Group G] [PseudoMetricSpace E] (f : G → E)
    (iso : ∀ h x, dist (f (h*x)) (f h) = dist (f x) (f 1))
    {W : Set G} {b : ℝ} (hb : ∀ x ∈ W, dist (f x) (f 1) ≤ b) (k : ℕ) :
    ∀ x ∈ W^k, dist (f x) (f 1) ≤ k*b := by
  induction k with
  | zero =>
    intro x hx
    have he : x = 1 := by simpa using hx
    simp [he]
  | succ k ih =>
    intro x hx
    rw [pow_succ] at hx
    obtain ⟨u,hu,v,hv,rfl⟩ := hx
    calc
      _ ≤ dist (f (u*v)) (f u) + dist (f u) (f 1) := dist_triangle .. 
      _ ≤ b + k*b := add_le_add (by rw [iso]; exact hb v hv) (ih u hu)
      _ = _ := by push_cast; ring

end
end YangMillsCycle
