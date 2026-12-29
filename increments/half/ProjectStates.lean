import Robust

/-! Restricting a fair spanning state to a chosen induced subgraph
gives the exact uniform law on its own edge subsets. -/
namespace OMA.S_half_connected_spanning_subgraphs.Dom
open SimpleGraph Finset FairStates Join
open scoped Classical
variable {n N : ℕ} {G : SimpleGraph (Fin N)}

def here (D : Set (Sym2 (Fin N))) (F : SimpleGraph (Fin N)) := F.edgeSet ⊆ D

lemma here_dep (D : Set (Sym2 (Fin N))) : Depends Dᶜ (here D) := by
  have hh (F H : SimpleGraph (Fin N)) (he : ∀ i j, s(i,j)∈Dᶜ → (F.Adj i j ↔ H.Adj i j))
      (hf : here D F) : here D H := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro h
      by_contra hn
      exact hn (hf ((mem_edgeSet F).mpr ((he x y hn).mpr ((mem_edgeSet H).mp h))))
  exact fun F H he => ⟨hh F H he,hh H F (fun _ _ h => (he _ _ h).symm)⟩

lemma restrict_pr (G A : SimpleGraph (Fin N)) (D : Set (Sym2 (Fin N)))
    (P : SimpleGraph (Fin N) → Prop) (hp : Depends D P)
    (ha : ∀ F, F ≤ G ∧ here D F ↔ F ≤ A) :
    pr G P = pr A P := by
  have hw : ways G (here D) = 2^A.edgeSet.ncard := by
    unfold ways
    rw [← all_count]
    exact congrArg Set.ncard (Set.ext fun F => ha F)
  have hb : ways G (fun F => P F ∧ here D F) = ways A P := by
    unfold ways
    apply congrArg Set.ncard
    ext F
    simp only [Set.mem_ofPred_eq,← ha]
    tauto
  have h := independent (G:=G) hp (here_dep D) disjoint_compl_right
  unfold pr at h ⊢
  rw [hw,hb,Nat.cast_pow,Nat.cast_ofNat] at h
  rw [eq_div_iff (by positivity)]
  apply (div_left_inj' (by positivity : (2:ℝ)^G.edgeSet.ncard ≠ 0)).mp
  rw [mul_div_assoc]
  exact h.symm

lemma unmap (K : SimpleGraph (Fin n)) (a : Fin n ↪ Fin N) : (K.map a).comap a=K := by
  ext i j
  exact SimpleGraph.map_adj_apply

lemma confined (a : Fin n ↪ Fin N) (F : SimpleGraph (Fin N)) :
    here (Set.range a.sym2Map) F → (F.comap a).map a = F := by
  intro h
  ext i j
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨x,y,e,rfl,rfl⟩;exact e
  intro e
  obtain ⟨z,hz⟩ := h ((mem_edgeSet _).mpr e)
  induction z using Sym2.inductionOn with
  | _ x y =>
    change s(a x,a y)=s(i,j) at hz
    rcases Sym2.eq_iff.mp hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨x,y,e,rfl,rfl⟩
    exact ⟨y,x,e,rfl,rfl⟩

lemma old_support (K : SimpleGraph (Fin n)) (a : Fin n ↪ Fin N) :
    here (Set.range a.sym2Map) (K.map a) := by
  unfold here
  rw [edgeSet_map]
  exact Set.image_subset_range _ _

lemma support_iff (G : SimpleGraph (Fin N)) (a : Fin n ↪ Fin N) (F : SimpleGraph (Fin N)) :
    F ≤ G ∧ here (Set.range a.sym2Map) F ↔ F ≤ (G.comap a).map a := by
  constructor
  · rintro ⟨hg,hh⟩
    have he : F.comap a ≤ G.comap a := fun _ _ e => hg e
    exact (confined a F hh).ge.trans (map_monotone a he)
  intro h
  refine ⟨?_,(edgeSet_mono h).trans (old_support _ _)⟩
  intro i j e
  obtain ⟨x,y,he,rfl,rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp (h e)
  exact he

theorem projection (G : SimpleGraph (Fin N)) (a : Fin n ↪ Fin N) :
    pr G (fun F => (F.comap a).Connected) = rel (G.comap a) := by
  let K := G.comap a
  let P := fun F : SimpleGraph (Fin N) => (F.comap a).Connected
  have hp : Depends (Set.range a.sym2Map) P := by
    intro F H he
    have hh : F.comap a=H.comap a := by
      ext x y
      exact he _ _ ⟨s(x,y),rfl⟩
    unfold P;rw [hh]
  have hw : ways (K.map a) P=ways K SimpleGraph.Connected := by
    symm
    unfold ways
    refine Set.ncard_congr (fun F _ => F.map a) ?_ ?_ ?_
    · rintro F ⟨h,e⟩
      exact ⟨map_monotone a h,by unfold P;rw [unmap];exact e⟩
    · exact fun F H _ _ e => SimpleGraph.map_injective a e
    rintro H ⟨h,e⟩
    refine ⟨H.comap a,⟨?_,e⟩,confined a H ((edgeSet_mono h).trans (old_support _ _))⟩
    intro i j he
    exact (SimpleGraph.map_adj_apply).mp (h he)
  change pr G P=rel K
  rw [restrict_pr G (K.map a) _ P hp (support_iff G a)]
  unfold rel pr
  rw [hw,edgeSet_map,Set.ncard_image_of_injective _ a.sym2Map.injective]

#print axioms restrict_pr
#print axioms confined
#print axioms projection
end OMA.S_half_connected_spanning_subgraphs.Dom
