import UFJoining

namespace ForestStep
open SimpleGraph
noncomputable section
variable {V : Type}

def mass (W : Set (Set (Sym2 V))) (P : Set (Sym2 V) → Prop) : ℤ :=
  ({T ∈ W | P T}.ncard : ℤ)

theorem mass_nat (W : Set (Set (Sym2 V))) (P : Set (Sym2 V) → Prop) :
    0 ≤ mass W P := Int.natCast_nonneg _

theorem mass_split [Fintype V] (W : Set (Set (Sym2 V))) (P Q : Set (Sym2 V) → Prop) :
    mass W P = mass W (fun T => P T ∧ Q T) + mass W (fun T => P T ∧ ¬ Q T) := by
  classical
  let X := {T ∈ W | P T ∧ Q T}
  let Y := {T ∈ W | P T ∧ ¬ Q T}
  have h : {T ∈ W | P T} = X ∪ Y := by
    ext T
    simp only [X,Y,Set.mem_union,Set.mem_ofPred_eq]
    tauto
  have hd : Disjoint X Y :=
    Set.disjoint_left.mpr (fun _ h₁ h₂ ↦ h₂.2.2 h₁.2.2)
  unfold mass
  rw [h,Set.ncard_union_eq hd,Nat.cast_add]

def linked (W : Set (Set (Sym2 V))) (a b : V) :=
  mass W (fun T ↦ connected T a b)

def triple (W : Set (Set (Sym2 V))) (a b c : V) :=
  mass W (fun T ↦ connected T a b ∧ connected T a c)

def overlap (W : Set (Set (Sym2 V))) (a b c d : V) :=
  mass W (fun T ↦ connected T a b ∧ connected T c d)

def shared (W : Set (Set (Sym2 V))) (a b c d : V) :=
  mass W (fun T ↦ (connected T a b ∧ connected T c d) ∧ connected T a c)

def paired (W : Set (Set (Sym2 V))) (a b c d : V) :=
  mass W (fun T ↦ (connected T a b ∧ connected T c d) ∧ ¬ connected T a c)

variable [Fintype V] (W : Set (Set (Sym2 V))) (a b c d : V)

theorem decompose_overlap :
    overlap W a b c d = shared W a b c d + paired W a b c d :=
  mass_split W (fun T ↦ connected T a b ∧ connected T c d) (fun T ↦ connected T a c)

theorem overlap_bound : overlap W a b c d ≤ linked W a b := by
  unfold overlap linked mass
  exact_mod_cast (Set.ncard_le_ncard
    (show {T ∈ W | connected T a b ∧ connected T c d} ⊆
      {T ∈ W | connected T a b} from fun _ h ↦ ⟨h.1,h.2.1⟩))

theorem decompose_link :
    linked W c d = overlap W a b c d + (keep W a b c d).ncard := by
  unfold linked
  rw [mass_split W _ (fun T ↦ connected T a b)]
  have h : (fun T ↦ connected T c d ∧ connected T a b) =
      (fun T ↦ connected T a b ∧ connected T c d) := by
    funext T
    exact propext and_comm
  have k : (fun T ↦ connected T c d ∧ ¬connected T a b) =
      (fun T ↦ ¬connected T a b ∧ connected T c d) := by
    funext T
    exact propext and_comm
  rw [h,k]
  rfl

variable (G : SimpleGraph V)
omit [Fintype V] in
theorem linked_zero (e f : Sym2 V) :
    linked (unmarked G e f) c d = reachCount G {e,f} ∅ c d := by
  simp only [linked, mass, unmarked, reachCount, connected, Set.empty_union]

theorem response_as_mass (hab : a ≠ b) :
    let e := s(a,b)
    let f := s(c,d)
    let X := unmarked G e f
    response G e f c d =
      (X.ncard : ℤ) * ((pass X a b c d).ncard + (pass X b a c d).ncard -
        overlap X a b c d) + linked X a b * linked X c d := by
  let e := s(a,b)
  let f := s(c,d)
  let X := unmarked G e f
  have hi : (X.ncard : ℤ) = linked X a b + onlyE G e f := by
    have hp := reach_and_extend G {e,f} ∅ a b hab (by simp [e]) (by simp)
    rw [show insert s(a,b) (∅ : Set (Sym2 V)) = {s(a,b)} by ext; simp] at hp
    unfold X
    rw [linked_zero]
    exact_mod_cast hp
  have hj : (reachCount G {e,f} {e} c d : ℤ) =
      (keep X a b c d).ncard + (pass X a b c d).ncard + (pass X b a c d).ncard := by
    exact_mod_cast split_connection G a b c d hab
  have hk : linked X c d = (reachCount G {e,f} ∅ c d : ℤ) := linked_zero c d G _ _
  have hm : linked X c d = overlap X a b c d + (keep X a b c d).ncard :=
    decompose_link X a b c d
  change (X.ncard : ℤ) * (reachCount G {e,f} {e} c d : ℤ) -
    (onlyE G e f : ℤ) * (reachCount G {e,f} ∅ c d : ℤ) =
    (X.ncard : ℤ) * ((pass X a b c d).ncard + (pass X b a c d).ncard -
      overlap X a b c d) + linked X a b * linked X c d
  rw [hi,hj,←hk,hm]
  ring

end
end ForestStep
