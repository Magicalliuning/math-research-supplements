import NeighborhoodBag
import EvenResidues

/-! The exact spectrum, with optional pre-attached vertices and linear
constraints on the new neighborhood multiplicities. -/
namespace OMA.S_half_connected_spanning_subgraphs.Bags
open SimpleGraph Finset Stars Tests Colors
open scoped Classical
variable {n r k d m : ℕ} {ι : Type}

theorem freq_stack (T : Fans n r) (U : Fans n k) :
    freq (stack T U)=freq T+freq U := by
  funext S
  have h := Equiv.sum_comp (finSumFinEquiv (m:=r) (n:=k)).symm
    (fun z => if Sum.elim T U z = S then (1:ℕ) else 0)
  rw [Fintype.sum_sum_type] at h
  have he {j : ℕ} (V : Fans n j) :
      (∑ i, if V i=S then (1:ℕ) else 0) = freq V S := by rw [sum_boole];rfl
  change (∑ i, if stack T U i=S then (1:ℕ) else 0) =
    (∑ i, if T i=S then 1 else 0) + ∑ i, if U i=S then 1 else 0 at h
  rw [he,he,he] at h
  exact h

lemma edges_add (u v : Bag n) : edges (u+v)=edges u+edges v := by
  simp only [edges,Pi.add_apply,add_mul,sum_add_distrib]

def Fits (A : Finset (Fin n) → Prop) (f : ι → Finset (Fin n) → ℕ) (q : ι → ℕ) (T : Fans n k) :=
  (∀ i, A (T i)) ∧ ∀ j, ∑ i, f j (T i)=q j

def Feasible (A : Finset (Fin n) → Prop) (f : ι → Finset (Fin n) → ℕ) (q : ι → ℕ) (u : Bag n) :=
  Allowed A u ∧ ∀ j, ∑ S, u S*f j S=q j

theorem feasible_iff (A : Finset (Fin n) → Prop) (f : ι → Finset (Fin n) → ℕ) (q : ι → ℕ)
    (T : Fans n k) : Feasible A f q (freq T) ↔ Fits A f q T := by
  simp only [Feasible, Fits,allowed_freq,aggregate T]

/-- The right side has only nonnegative integer multiplicities,
linear constraints, and a signed sum of monomials. -/
theorem spectrum (o : Fin n) (G : SimpleGraph (Fin n)) (T : Fans n r)
    (A : Finset (Fin n) → Prop) (f : ι → Finset (Fin n) → ℕ) (q : ι → ℕ)
    (k m z : ℕ) :
    (∃ U : Fans n k, Fits A f q U ∧
      (Stars.attach G (stack T U)).edgeSet.ncard=m ∧ connectingCount (Stars.attach G (stack T U))=z) ↔
    ∃ u : Bag n, count u=k ∧ Feasible A f q u ∧
      G.edgeSet.ncard + (edges (freq T) + edges u) = m ∧ score G (freq T + u)=z := by
  constructor
  · rintro ⟨U,ha,he,hc⟩
    refine ⟨freq U,count_freq _,(feasible_iff _ _ _ _).mpr ha,?_,?_⟩
    · rwa [size_value,freq_stack,edges_add] at he
    rw [← freq_stack,← count_value o,hc]
  rintro ⟨u,hu,hf,he,hc⟩
  obtain ⟨U,rfl⟩ := realize u hu
  refine ⟨U,(feasible_iff _ _ _ _).mp hf,?_,?_⟩
  · rwa [size_value,freq_stack,edges_add]
  rw [← freq_stack,← count_value o] at hc
  exact_mod_cast hc

theorem exact_half (o : Fin n) (G : SimpleGraph (Fin n)) (T : Fans n r)
    (A : Finset (Fin n) → Prop) (f : ι → Finset (Fin n) → ℕ) (q : ι → ℕ)
    (k m : ℕ) :
    (∃ U : Fans n k, Fits A f q U ∧
      (Stars.attach G (stack T U)).edgeSet.ncard=m ∧ IsHalfConnected (Stars.attach G (stack T U))) ↔
    ∃ u : Bag n, count u=k ∧ Feasible A f q u ∧
      G.edgeSet.ncard + (edges (freq T) + edges u) = m ∧
      2 * score G (freq T + u) = (2:ℤ)^m := by
  constructor
  · rintro ⟨U,ha,he,hc⟩
    refine ⟨freq U,count_freq _,(feasible_iff _ _ _ _).mpr ha,?_,?_⟩
    · rwa [size_value,freq_stack,edges_add] at he
    rw [← freq_stack,← count_value o,← he]
    exact_mod_cast (show 2 * connectingCount _ = 2 ^ _ from hc)
  rintro ⟨u,hu,hf,he,hc⟩
  obtain ⟨U,rfl⟩ := realize u hu
  have hh : (Stars.attach G (stack T U)).edgeSet.ncard=m := by
    rwa [size_value,freq_stack,edges_add]
  refine ⟨U,(feasible_iff _ _ _ _).mp hf,hh,?_⟩
  rw [← freq_stack,← count_value o,← hh] at hc
  unfold IsHalfConnected
  exact_mod_cast hc

#print axioms freq_stack
#print axioms feasible_iff
#print axioms spectrum
#print axioms exact_half
end OMA.S_half_connected_spanning_subgraphs.Bags
