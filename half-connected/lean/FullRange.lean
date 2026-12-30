import EarlierPairs
import Packed13
import PackedMore
import Packed14
import Packed15
import Packed16
import Four21
import Swap22a
import Swap23a
import Swap24a
import Swap25a

/-! Combine individual witnesses into lists with certified pairwise
nonisomorphism.  Each length is a lower bound, never a classification. -/
open SimpleGraph Finset
namespace OMA.S_half_connected_spanning_subgraphs
open RootDP Join
namespace Wave2
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
variable {n m k m' k' : ℕ}

def Distinct (A B : SimpleGraph (Fin n)) := IsEmpty (A ≃g B)
def AtLeast (n k : ℕ) : Prop :=
  ∃ L : List (SimpleGraph (Fin n)), L.length = k ∧
    (∀ G ∈ L, IsHalfConnected G) ∧ L.Pairwise Distinct

private def Size (n m k : ℕ) : Prop :=
  ∃ L : List (SimpleGraph (Fin n)), L.length = k ∧
    (∀ G ∈ L, IsHalfConnected G ∧ G.edgeSet.ncard = m) ∧ L.Pairwise Distinct

private lemma singleton {G : SimpleGraph (Fin n)} (h : IsHalfConnected G)
    (e : G.edgeSet.ncard = m) : Size n m 1 :=
  ⟨[G],rfl,by simpa using And.intro h e,by simp⟩

private lemma pair {G H : SimpleGraph (Fin n)} (hg : IsHalfConnected G)
    (hh : IsHalfConnected H) (hm : G.edgeSet.ncard = m)
    (he : G.edgeSet.ncard = H.edgeSet.ncard) (hne : IsEmpty (G ≃g H)) :
    Size n m 2 := by
  refine ⟨[G,H],rfl,?_,?_⟩
  · intro J hJ
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hJ
    rcases hJ with rfl|rfl
    · exact ⟨hg,hm⟩
    · exact ⟨hh,he.symm.trans hm⟩
  · simpa [Distinct] using hne

private lemma merge (hs : Size n m k) (ht : Size n m' k') (hne : m ≠ m') :
    AtLeast n (k+k') := by
  obtain ⟨S,hS,hc,hp⟩ := hs
  obtain ⟨T,hT,hd,hq⟩ := ht
  refine ⟨S++T, by rw [List.length_append,hS,hT],?_,?_⟩
  · intro G hG
    exact (List.mem_append.mp hG).elim (fun h => (hc G h).1) (fun h => (hd G h).1)
  · refine List.pairwise_append.mpr ⟨hp,hq,?_⟩
    intro G hG H hH
    exact ⟨fun e => hne ((hc _ hG).2.symm.trans
      ((Set.ncard_congr' e.mapEdgeSet).trans (hd _ hH).2))⟩

private lemma ecard (L : List (Fin n × Fin n))
    (h : (edgeList L.toFinset univ).card = m) :
    (listed L.toFinset).edgeSet.ncard = m := by
  rwa [edgeList_correct,inside_full] at h

private lemma three13 : Size 13 32 3 := by
  let A := listed edges13.toFinset
  let B := listed edges13b.toFinset
  let C := listed edges13c.toFinset
  have ab : Distinct A B := by
    apply distinguish 0 6
    simp only [A,B,incident_fast,degree_fast]
    decide +kernel
  have ac : Distinct A C := by
    apply distinguish 0 6
    simp only [A,C,incident_fast,degree_fast]
    decide +kernel
  have bc : Distinct B C := by
    apply distinguish 12 7
    simp only [B,C,incident_fast,degree_fast]
    decide +kernel
  refine ⟨[A,B,C],rfl,?_,?_⟩
  · intro G hG
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hG
    rcases hG with rfl|rfl|rfl
    · exact ⟨packed13,ecard edges13 (by decide +kernel)⟩
    · exact ⟨packed13b,ecard edges13b (by decide +kernel)⟩
    · exact ⟨packed13c,ecard edges13c (by decide +kernel)⟩
  · simp [ab,ac,bc]

open Case21a in
private theorem same21a : graph.edgeSet.ncard = alternative.edgeSet.ncard := by
  have hp := same_card_pow
  rcases lt_trichotomy graph.edgeSet.ncard alternative.edgeSet.ncard with h|h|h
  · exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) h).ne hp).elim
  · exact h
  · exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) h).ne hp.symm).elim

open Case21b in
private theorem same21b : graph.edgeSet.ncard = alternative.edgeSet.ncard := by
  have hp := same_card_pow
  rcases lt_trichotomy graph.edgeSet.ncard alternative.edgeSet.ncard with h|h|h
  · exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) h).ne hp).elim
  · exact h
  · exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) h).ne hp.symm).elim

open Case22a in
private theorem same22a : graph.edgeSet.ncard = alternative.edgeSet.ncard := by
  have h₁ : Frame embedL embedR 0 1 0 1 := by constructor <;> decide +kernel
  have h₂ : Frame embedL reversedR 0 1 1 0 := by constructor <;> decide +kernel
  have h₃ : ¬GR.Adj 0 1 := by
    change ¬((0 : Fin 12) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
    decide +kernel
  have hp : 2 ^ graph.edgeSet.ncard = 2 ^ alternative.edgeSet.ncard :=
    (twist_counts (H := GL) h₁ h₂ h₃).2
  rcases lt_trichotomy graph.edgeSet.ncard alternative.edgeSet.ncard with h|h|h
  · exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) h).ne hp).elim
  · exact h
  · exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) h).ne hp.symm).elim

open Case23a in
private theorem same23a : graph.edgeSet.ncard = alternative.edgeSet.ncard := by
  have h₁ : Frame embedL embedR 0 1 0 1 := by constructor <;> decide +kernel
  have h₂ : Frame embedL reversedR 0 1 1 0 := by constructor <;> decide +kernel
  have h₃ : ¬GR.Adj 0 1 := by
    change ¬((0 : Fin 13) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
    decide +kernel
  have hp : 2 ^ graph.edgeSet.ncard = 2 ^ alternative.edgeSet.ncard :=
    (twist_counts (H := GL) h₁ h₂ h₃).2
  rcases lt_trichotomy graph.edgeSet.ncard alternative.edgeSet.ncard with h|h|h
  · exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) h).ne hp).elim
  · exact h
  · exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) h).ne hp.symm).elim

open Case24a in
private theorem same24a : graph.edgeSet.ncard = alternative.edgeSet.ncard := by
  have h₁ : Frame embedL embedR 0 1 0 1 := by constructor <;> decide +kernel
  have h₂ : Frame embedL reversedR 0 1 1 0 := by constructor <;> decide +kernel
  have h₃ : ¬GR.Adj 0 1 := by
    change ¬((0 : Fin 13) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
    decide +kernel
  have hp : 2 ^ graph.edgeSet.ncard = 2 ^ alternative.edgeSet.ncard :=
    (twist_counts (H := GL) h₁ h₂ h₃).2
  rcases lt_trichotomy graph.edgeSet.ncard alternative.edgeSet.ncard with h|h|h
  · exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) h).ne hp).elim
  · exact h
  · exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) h).ne hp.symm).elim

open Case25a in
private theorem same25a : graph.edgeSet.ncard = alternative.edgeSet.ncard := by
  have h₁ : Frame embedL embedR 0 1 0 1 := by constructor <;> decide +kernel
  have h₂ : Frame embedL reversedR 0 1 1 0 := by constructor <;> decide +kernel
  have h₃ : ¬GR.Adj 0 1 := by
    change ¬((0 : Fin 14) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
    decide +kernel
  have hp : 2 ^ graph.edgeSet.ncard = 2 ^ alternative.edgeSet.ncard :=
    (twist_counts (H := GL) h₁ h₂ h₃).2
  rcases lt_trichotomy graph.edgeSet.ncard alternative.edgeSet.ncard with h|h|h
  · exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) h).ne hp).elim
  · exact h
  · exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) h).ne hp.symm).elim

theorem equal_size_extended {n : ℕ} (hl : 13 ≤ n) (hu : n ≤ 25) :
    ∃ A B : SimpleGraph (Fin n), IsHalfConnected A ∧ IsHalfConnected B ∧
      A.edgeSet.ncard = B.edgeSet.ncard ∧ IsEmpty (A ≃g B) := by
  by_cases h : n ≤ 20
  · exact equal_size_pairs hl h
  rcases show n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 by omega with rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,Case21a.checked.1,Case21a.alternative_half,same21a,Case21a.separate⟩
  · exact ⟨_,_,Case22a.checked.1,Case22a.alternative_half,same22a,Case22a.separate⟩
  · exact ⟨_,_,Case23a.checked.1,Case23a.alternative_half,same23a,Case23a.separate⟩
  · exact ⟨_,_,Case24a.checked.1,Case24a.alternative_half,same24a,Case24a.separate⟩
  · exact ⟨_,_,Case25a.checked.1,Case25a.alternative_half,same25a,Case25a.separate⟩

def bound (n : ℕ) := if n = 13 then 5 else if n ≤ 16 then 3 else if n = 21 then 4 else 2

theorem by_order (n : ℕ) (hl : 13 ≤ n) (hu : n ≤ 25) : AtLeast n (bound n) := by
  rcases show n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 21 ∨ (17 ≤ n ∧ n ≠ 21) by
    omega with rfl|rfl|rfl|rfl|rfl|hr
  · exact merge three13
      (pair Case13.checked.1 Case13.alternative_half Case13.checked.2.1
         Case13.same_size Case13.separate) (by decide)
  · exact merge (singleton packed14 (ecard edges14 (m := 34) (by decide +kernel)))
      (pair Case14.checked.1 Case14.alternative_half Case14.checked.2.1
         Case14.same_size Case14.separate) (by decide)
  · exact merge (singleton packed15 (ecard edges15 (m := 38) (by decide +kernel)))
      (pair Case15.checked.1 Case15.alternative_half Case15.checked.2.1
         Case15.same_size Case15.separate) (by decide)
  · exact merge (singleton packed16 (ecard edges16 (m := 41) (by decide +kernel)))
      (pair Case16.checked.1 Case16.alternative_half Case16.checked.2.1
         Case16.same_size Case16.separate) (by decide)
  · exact merge (pair Case21a.checked.1 Case21a.alternative_half Case21a.checked.2.1
        same21a Case21a.separate) (pair Case21b.checked.1 Case21b.alternative_half
        Case21b.checked.2.1 same21b Case21b.separate) (by decide)
  · obtain ⟨A,B,hA,hB,_,hab⟩ := equal_size_extended hl hu
    have he : bound n = 2 := by unfold bound; split_ifs <;> omega
    rw [he]
    exact ⟨[A,B],rfl,by simp [hA,hB],by simpa [Distinct] using hab⟩

theorem different_orders {A : SimpleGraph (Fin m)} {B : SimpleGraph (Fin n)}
    (h : m ≠ n) : IsEmpty (A ≃g B) := by
  refine ⟨fun e => h ?_⟩
  simpa using Fintype.card_congr e.toEquiv

theorem joint_bound :
    (∀ n, 13 ≤ n → n ≤ 25 → AtLeast n (bound n)) ∧
    (List.range' 13 13 |>.map bound).sum = 34 :=
  ⟨by_order, by decide +kernel⟩

#print axioms different_orders
#print axioms equal_size_extended
#print axioms joint_bound
end Wave2
end OMA.S_half_connected_spanning_subgraphs
