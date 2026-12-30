import IndependentStars

/-! Complementary edge colors. The signed excess over half is exactly the
difference between the two homogeneous outcomes of any state permutation. -/
namespace OMA.S_half_connected_spanning_subgraphs.Opposite
open SimpleGraph Join FairStates
open scoped Classical
variable {n : ℕ} {G F : SimpleGraph (Fin n)}
variable {P Q : SimpleGraph (Fin n) → Prop}

lemma part (G : SimpleGraph (Fin n)) (P Q : SimpleGraph (Fin n) → Prop) :
    ways G (fun F => P F ∧ Q F) + ways G (fun F => P F ∧ ¬Q F) = ways G P := by
  have he : {F | F ≤ G ∧ P F ∧ Q F} ∪ {F | F ≤ G ∧ P F ∧ ¬Q F} = {F | F ≤ G ∧ P F} := by
    ext; simp only [Set.mem_union,Set.mem_ofPred_eq];tauto
  have hd : Disjoint {F | F ≤ G ∧ P F ∧ Q F} {F | F ≤ G ∧ P F ∧ ¬Q F} :=
    Set.disjoint_left.mpr (fun _ h f => f.2.2 h.2.2)
  unfold ways
  rw [← Set.ncard_union_eq hd,he]

theorem balance (G : SimpleGraph (Fin n)) (P Q : SimpleGraph (Fin n) → Prop) :
    ways G (fun F => P F ∧ Q F) + 2^G.edgeSet.ncard =
      ways G P + ways G Q + ways G (fun F => ¬P F ∧ ¬Q F) := by
  have h1 := part G P Q
  have h2 := part G (fun F => ¬Q F) P
  have h3 := part G (fun _ => True) Q
  have e1 : (fun F => ¬Q F ∧ P F) = (fun F => P F ∧ ¬Q F) :=
    funext fun _ => propext and_comm
  have e2 : (fun F => ¬Q F ∧ ¬P F) = (fun F => ¬P F ∧ ¬Q F) :=
    funext fun _ => propext and_comm
  rw [e1,e2] at h2
  simp only [true_and] at h3
  have ht : ways G (fun _ => True) = 2^G.edgeSet.ncard := by
    simp only [ways,and_true,all_count]
  have h4 : ways G Q + ways G (fun F => ¬ Q F)=2^G.edgeSet.ncard := h3.trans ht
  clear h3
  omega

lemma double_flip (hf : F ≤ G) : G \ (G \ F)=F := by
  ext i j
  rw [sdiff_adj,sdiff_adj]
  exact ⟨fun h => Classical.byContradiction fun hn => h.2 ⟨h.1,hn⟩,
    fun h => ⟨hf h,fun ht => ht.2 h⟩⟩

theorem flip_ways (G : SimpleGraph (Fin n)) (P : SimpleGraph (Fin n) → Prop) :
    ways G (fun F => P (G \ F)) = ways G P := by
  unfold ways
  refine Set.ncard_congr (fun F _ => G \ F) (fun F h => ⟨sdiff_le,h.2⟩) ?_ ?_
  · intro F H hf hh he
    have he' := congrArg (fun X => G \ X) he
    rwa [double_flip hf.1,double_flip hh.1] at he'
  rintro F ⟨hf,hp⟩
  refine ⟨G \ F,⟨sdiff_le,?_⟩,double_flip hf⟩
  change P (G \ (G \ F))
  rwa [double_flip hf]

theorem flip_pr (G : SimpleGraph (Fin n)) (P : SimpleGraph (Fin n) → Prop) :
    pr G (fun F => P (G \ F)) = pr G P := by rw [pr,pr,flip_ways]

def both (G F : SimpleGraph (Fin n)) : Prop := F.Connected ∧ (G \ F).Connected
def neither (G F : SimpleGraph (Fin n)) : Prop := ¬F.Connected ∧ ¬(G \ F).Connected

theorem exact_count (G : SimpleGraph (Fin n)) :
    ways G (both G) + 2^G.edgeSet.ncard =
      2 * connectingCount G + ways G (neither G) := by
  have hh := balance G SimpleGraph.Connected (fun F => (G \ F).Connected)
  rw [flip_ways G SimpleGraph.Connected,← two_mul] at hh
  exact hh

theorem half_iff (G : SimpleGraph (Fin n)) :
    IsHalfConnected G ↔ ways G (both G) = ways G (neither G) := by
  have := exact_count G
  unfold IsHalfConnected
  omega

theorem half_pr (hg : IsHalfConnected G) : pr G (both G)=pr G (neither G) := by
  rw [pr,pr,(half_iff _).mp hg]

lemma dep_flip {S : Set (Sym2 (Fin n))} (h : Depends S P) (G : SimpleGraph (Fin n)) :
    Depends S (fun F => P (G \ F)) := by
  intro F H he
  apply h
  intro i j hij
  rw [sdiff_adj,sdiff_adj,he i j hij]

theorem split_lower {S T : Set (Sym2 (Fin n))}
    (hg : IsHalfConnected G) (hp : Depends S P) (hq : Depends T Q) (hd : Disjoint S T)
    (ep : ∀ F ≤ G, F.Connected → P F) (eq : ∀ F ≤ G, F.Connected → Q F) :
    (1-pr G P)*(1-pr G Q) ≤ pr G (both G) := by
  rw [half_pr hg,← FairStates.compl,← FairStates.compl,
    ← flip_pr G (fun F => ¬Q F),← independent (dep_not hp) (dep_flip (dep_not hq) G) hd]
  apply pr_mono
  exact fun F hf h => ⟨fun hc => h.1 (ep F hf hc),fun hc => h.2 (eq _ sdiff_le hc)⟩

theorem nonedge_lower (hg : IsHalfConnected G) {x y : Fin n}
    (hn : x≠y) (he : ¬ G.Adj x y) :
    (1/2:ℝ)^(G.degree x+G.degree y) ≤ pr G (both G) := by
  have hh := split_lower hg (live_dep G x) (live_dep G y) (disjoint_star hn he)
    (fun _ hf hc => live_of_connected hf hc hn)
    (fun _ hf hc => live_of_connected hf hc hn.symm)
  rw [prob_live,prob_live,sub_sub_cancel,sub_sub_cancel,← pow_add] at hh
  exact hh

#print axioms balance
#print axioms exact_count
#print axioms half_iff
#print axioms split_lower
#print axioms nonedge_lower
end OMA.S_half_connected_spanning_subgraphs.Opposite
