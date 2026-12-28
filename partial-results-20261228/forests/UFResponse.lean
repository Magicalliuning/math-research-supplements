import UFSlice

open SimpleGraph OMA.S_opg_negative_association_in_uniform_forests
noncomputable section
namespace ForestStep

variable {V : Type}

theorem insert_iff (T : Set (Sym2 V)) (a b : V)
    (hne : a ≠ b) (hna : s(a,b) ∉ T) :
    (fromEdgeSet (insert s(a,b) T)).IsAcyclic ↔
      (fromEdgeSet T).IsAcyclic ∧ ¬ (fromEdgeSet T).Reachable a b := by
  rw [show insert s(a,b) T = T ∪ {s(a,b)} by ext i; simp [or_comm], fromEdgeSet_union]
  change (fromEdgeSet T ⊔ edge a b).IsAcyclic ↔ _
  rw [isAcyclic_sup_fromEdgeSet_iff]
  simp [hne,fromEdgeSet_adj,hna]

/-- A forest on the common background, with S inserted prior to the connectivity test. -/
def reachCount (G : SimpleGraph V) (C S : Set (Sym2 V)) (a b : V) : ℕ :=
  {T ∈ eligible G C S | (fromEdgeSet (S ∪ T)).Reachable a b}.ncard

variable [Fintype V] (G : SimpleGraph V)

theorem reach_and_extend (C S : Set (Sym2 V)) (a b : V) (hne : a ≠ b)
    (hc : s(a,b) ∈ C) (hs : s(a,b) ∉ S) :
    (eligible G C S).ncard =
      reachCount G C S a b + (eligible G C (insert s(a,b) S)).ncard := by
  classical
  let X := eligible G C S
  let Y := eligible G C (insert s(a,b) S)
  let K := {T ∈ X | (fromEdgeSet (S ∪ T)).Reachable a b}
  have eq : ∀ T, T ∈ Y ↔ T ∈ X ∧ ¬ (fromEdgeSet (S ∪ T)).Reachable a b := by
    intro T
    have h : insert s(a,b) S ∪ T = insert s(a,b) (S ∪ T) := by ext; simp [or_assoc]
    simp only [X,Y,eligible,Set.mem_ofPred_eq,h]
    constructor
    · rintro ⟨hG, hd, hA⟩
      have hT : s(a,b) ∉ T := fun h ↦ Set.disjoint_left.mp hd h hc
      have hp := (insert_iff (S ∪ T) a b hne (by simp [hT,hs])).mp hA
      exact ⟨⟨hG,hd,hp.1⟩,hp.2⟩
    · rintro ⟨⟨hG, hd, hA⟩,nh⟩
      have hT : s(a,b) ∉ T := fun h ↦ Set.disjoint_left.mp hd h hc
      exact ⟨hG,hd,(insert_iff (S ∪ T) a b hne (by simp [hT,hs])).mpr ⟨hA,nh⟩⟩
  have hu : K ∪ Y = X := by
    ext T
    simp only [K,Set.mem_union, Set.mem_ofPred_eq,eq]
    tauto
  have hd : Disjoint K Y :=
    Set.disjoint_left.mpr (fun T ht hu ↦ ((eq T).mp hu).2 ht.2)
  change X.ncard = K.ncard + Y.ncard
  rw [← Set.ncard_union_eq hd,hu]

variable (e f : Sym2 V)

def response (c d : V) : ℤ :=
  (base G e f : ℤ) * reachCount G {e,f} {e} c d -
    (onlyE G e f : ℤ) * reachCount G {e,f} ∅ c d

theorem slack_response (c d : V) (he : e ∈ G.edgeSet) (hf : s(c,d) ∈ G.edgeSet)
    (hn : e ≠ s(c,d)) :
    slack G e s(c,d) = response G e s(c,d) c d := by
  have hcd : c ≠ d := (show G.Adj c d from hf).ne
  let b := s(c,d)
  have h₀ : base G e b = reachCount G {e,b} ∅ c d + onlyF G e b := by
    have h := reach_and_extend G {e,b} ∅ c d hcd (by simp [b]) (by simp)
    rw [show insert s(c,d) (∅ : Set (Sym2 V)) = {s(c,d)} by ext; simp] at h
    exact h
  have h₁ : onlyE G e b = reachCount G {e,b} {e} c d + together G e b := by
    have h := reach_and_extend G {e,b} {e} c d hcd (by simp [b]) (by simp [hn.symm])
    rw [Set.pair_comm s(c,d) e] at h
    exact h
  rw [signed_determinant G e _ he hf hn]
  unfold response
  change (onlyE G e b : ℤ) * onlyF G e b - (base G e b : ℤ) * together G e b = _
  change _ = (base G e b : ℤ) * reachCount G {e,b} {e} c d -
    (onlyE G e b : ℤ) * reachCount G {e,b} ∅ c d
  rw [h₀,h₁]
  push_cast
  ring

theorem response_iff :
    OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1.H2 ↔
    ∀ (A : Type) [Fintype A] (H : SimpleGraph A) (a b c d : A),
      admissible H s(a,b) s(c,d) → 0 ≤ response H s(a,b) s(c,d) c d := by
  rw [statement_iff]
  constructor
  · intro h A _ H a b c d hp
    rw [← slack_response H _ c d hp.1 hp.2.1 hp.2.2.1]
    exact h A H _ _ hp
  · intro h A _ H i j hp
    obtain ⟨a,b⟩ := i
    obtain ⟨c,d⟩ := j
    rw [slack_response H _ c d hp.1 hp.2.1 hp.2.2.1]
    exact h A H a b c d hp

end ForestStep
