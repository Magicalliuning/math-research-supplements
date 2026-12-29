import EdgeBundle
import SignSum

/-! The new edges match the short row B to all but one of the labels in A.
The unused position is the zero slot of a permutation. -/
namespace OMA.S_half_connected_spanning_subgraphs.Matching
open SimpleGraph Join Bundle Equiv Equiv.Perm Finset
open scoped Classical
variable {k n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A : Labels k → Fin n} {B : Fin k → Fin n}

structure Ports (H : SimpleGraph (Fin n)) (A : Labels k → Fin n) (B : Fin k → Fin n) : Prop where
  injA : Function.Injective A
  injB : Function.Injective B
  apart : ∀ i j, A i ≠ B j
  empty : ∀ i j, ¬H.Adj (A i) (B j)

def headRow (A : Labels k → Fin n) (π : Order k) (j : Fin k) := A (π j.succ)

def close (G : SimpleGraph (Fin n)) (A : Labels k → Fin n) (B : Fin k → Fin n)
    (π : Order k) := G ⊔ links (headRow A π) B univ

lemma fresh_ports (h : Ports H A B) (π : Order k) : Fresh H (headRow A π) B where
  distinct _ := h.apart _ _
  separate _ _ _ he := h.injB he
  noFlip _ _ he := (h.apart _ _ he).elim
  absent _ := h.empty _ _

theorem same_size (h : Ports H A B) (π : Order k) :
    2^(close H A B π).edgeSet.ncard = 2^k * 2^H.edgeSet.ncard := by
  simpa only [close,card_univ,Fintype.card_fin] using bundle_total (fresh_ports h π) univ

lemma cross (h : ∀ i j, A i ≠ B j) (G : SimpleGraph (Fin n)) (π : Order k) (i : Fin k) :
    (close G A B π).Reachable (A (π i.succ)) (B i) :=
  (show (close G A B π).Adj (A (π i.succ)) (B i) from
    Or.inr (present (mem_univ i) (h _ i))).reachable

lemma along {π : Order k} {x y : Fin n} (e : G.Reachable x y) :
    (close G A B π).Reachable x y := e.mono le_sup_left

def Separated {ι : Type} (G : SimpleGraph (Fin n)) (a : ι → Fin n) :=
  ∀ i j, G.Reachable (a i) (a j) → i=j

def Covers (G : SimpleGraph (Fin n)) (A : Labels k → Fin n) :=
  ∀ v, ∃ i, G.Reachable (A i) v

structure Layout (G : SimpleGraph (Fin n)) (A : Labels k → Fin n) (B : Fin k → Fin n)
    (τ : Order k) : Prop where
  covers : Covers G A
  sep : Separated G A
  ties : ∀ i : Fin k, G.Reachable (A (τ i.succ)) (B i)

lemma Layout.unique {τ σ : Order k} (h : Layout G A B τ) (h' : Layout G A B σ) : τ=σ := by
  apply unique_completion
  intro i
  exact h.sep _ _ ((h.ties i).trans (h'.ties i).symm)

theorem layout_of_cover (hs : Separated G A) (ht : Separated G B) (hc : Covers G A) :
    ∃ τ, Layout G A B τ := by
  choose t hp using fun i => hc (B i)
  have hi : Function.Injective t := by
    intro i j h
    exact ht i j ((hp i).symm.trans (by rw [h]; exact hp j))
  obtain ⟨τ,hτ⟩ := completion hi
  exact ⟨τ,hc,hs,fun i => by rw [hτ]; exact hp i⟩

private lemma global_cycle {τ : Order k} (h : Layout G A B τ) (π : Order k)
    (hc : (close G A B π).Connected) : Around (π⁻¹ * τ) := by
  let ρ := π⁻¹ * τ
  let P := fun v => ∃ i, ρ.SameCycle 0 i ∧ G.Reachable (A (π i)) v
  have atA (i) : P (A (π i)) ↔ ρ.SameCycle 0 i := by
    refine ⟨?_,fun hi => ⟨i,hi,.refl _⟩⟩
    rintro ⟨j,hj,he⟩
    exact π.injective (h.sep _ _ he) ▸ hj
  have alongG {v w} (hr : G.Reachable v w) : P v ↔ P w := by
    refine exists_congr fun i => and_congr Iff.rfl ?_
    exact ⟨fun e => e.trans hr,fun e => e.trans hr.symm⟩
  have atB (j : Fin k) : P (A (π j.succ)) ↔ P (B j) := by
    have hlink : G.Reachable (A (π (ρ j.succ))) (B j) := by
      simpa [ρ] using h.ties j
    rw [← alongG hlink,atA,atA,sameCycle_apply_right]
  have step (v w) (he : (close G A B π).Adj v w) : P v ↔ P w := by
    rcases he with he|he
    · exact alongG he.reachable
    obtain ⟨j,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := at_link he
    · exact atB j
    · exact (atB j).symm
  intro i
  exact (atA i).mp ((propagate hc P step _ _).mp ((atA 0).mpr (.refl ρ 0)))

private lemma connected_cycle {τ : Order k} (h : Layout G A B τ)
    (ha : ∀ i j, A i ≠ B j) (π : Order k)
    (ho : Around (π⁻¹ * τ)) : (close G A B π).Connected := by
  let ρ := π⁻¹ * τ
  let K := close G A B π
  have ht (i : Fin k) : K.Reachable (A (π i.succ)) (A (π (ρ i.succ))) := by
    have he : G.Reachable (A (π (ρ i.succ))) (B i) := by simpa [ρ] using h.ties i
    exact (cross ha G π i).trans (along he.symm)
  have hr (i : Labels k) : K.Reachable (A (π i)) (A (π 0)) := by
    obtain ⟨j,hj⟩ := (ho i).symm.exists_nat_pow_eq
    change (ρ^j) i = 0 at hj
    induction j generalizing i with
    | zero =>
      have : i=0 := by simpa using hj
      rw [this]
    | succ j ih =>
      cases i using Fin.cases with
      | zero => exact .refl _
      | succ i =>
        rw [pow_succ,Equiv.Perm.mul_apply] at hj
        exact (ht i).trans (ih _ hj)
  rw [connected_iff_exists_forall_reachable]
  refine ⟨A (π 0), fun v => ?_⟩
  obtain ⟨j,hj⟩ := h.covers v
  obtain ⟨i,rfl⟩ := π.surjective j
  exact (hr i).symm.trans (along hj)

theorem cycle_test {τ : Order k} (h : Layout G A B τ) (ha : ∀ i j, A i ≠ B j)
    (π : Order k) : (close G A B π).Connected ↔ Around (π⁻¹ * τ) :=
  ⟨global_cycle h π,connected_cycle h ha π⟩

#print axioms same_size
#print axioms cycle_test
end OMA.S_half_connected_spanning_subgraphs.Matching
