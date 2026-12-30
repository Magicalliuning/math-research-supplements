import RankTail

/-! Independence and the exact distribution of the induced states of a
partition. All graphs on induced vertex types are ordinary simple graphs. -/
namespace OMA.S_half_connected_spanning_subgraphs.Opposite
open SimpleGraph Join FairStates Structure
open scoped Classical
variable {n k : ℕ} {G F : SimpleGraph (Fin n)} {c : Fin n → Fin k}
variable {U V : Set (Fin n)}

def area (U : Set (Fin n)) : Set (Sym2 (Fin n)) :=
  {e | ∀ i ∈ e, i∈U}

lemma area_pair {x y : Fin n} : s(x,y) ∈ area U ↔ x∈U ∧ y∈U := by
  exact ⟨fun h => ⟨h _ (Sym2.mem_iff.mpr (Or.inl rfl)),h _ (Sym2.mem_iff.mpr (Or.inr rfl))⟩,
    fun h i hi => (Sym2.mem_iff.mp hi).elim (fun e => e.symm ▸ h.1) (fun e => e.symm ▸ h.2)⟩

def onlyIn (U : Set (Fin n)) (F : SimpleGraph (Fin n)) : Prop :=
  ∀ i j, F.Adj i j → i∈U ∧ j∈U

lemma area_dep (U : Set (Fin n)) (P : SimpleGraph U → Prop) :
    Depends (area U) (fun F => P (F.induce U)) := by
  intro F H e
  have h : F.induce U = H.induce U := by
    ext i j
    exact e i j (area_pair.mpr ⟨i.property,j.property⟩)
  change P (F.induce U) ↔ P (H.induce U)
  rw [h]

lemma only_dep (U : Set (Fin n)) : Depends (area U)ᶜ (onlyIn U) := by
  intro F H e
  refine ⟨fun h i j he => ?_,fun h i j he => ?_⟩
  · by_contra hn
    exact hn (h i j ((e i j (fun hm => hn (area_pair.mp hm))).mpr he))
  by_contra hn
  exact hn (h i j ((e i j (fun hm => hn (area_pair.mp hm))).mp he))

lemma only_count (G : SimpleGraph (Fin n)) (U : Set (Fin n)) (P : SimpleGraph U → Prop) :
    ways G (fun F => P (F.induce U) ∧ onlyIn U F) =
      {L : SimpleGraph U | L ≤ G.induce U ∧ P L}.ncard := by
  let f : U ↪ Fin n := Function.Embedding.subtype (fun i => i∈U)
  have he (F : SimpleGraph (Fin n)) (h : onlyIn U F) : (F.induce U).map f=F := by
    ext i j
    rw [map_adj f]
    constructor
    · rintro ⟨a,b,e,rfl,rfl⟩
      exact e
    intro e
    exact ⟨⟨i,(h i j e).1⟩,⟨j,(h i j e).2⟩,e,rfl,rfl⟩
  unfold ways
  refine Set.ncard_congr (fun F _ => F.induce U) ?_ ?_ ?_
  · exact fun F h => ⟨fun _ _ e => h.1 e,h.2.1⟩
  · intro F H hf hh eq
    have ha := congrArg (fun K => K.map f) eq
    rwa [he _ hf.2.2,he _ hh.2.2] at ha
  rintro L ⟨hl,hp⟩
  have eq : (L.map f).induce U=L := comap_map_eq f L
  refine ⟨L.map f,⟨(map_le_iff_le_comap f L G).mpr hl,?_,?_⟩,eq⟩
  · rwa [eq]
  intro i j e
  obtain ⟨x,y,_,rfl,rfl⟩ := (map_adj f L i j).mp e
  exact ⟨x.property,y.property⟩

noncomputable def localRel (G : SimpleGraph (Fin n)) (U : Set (Fin n)) :=
  (connCount (G.induce U):ℝ) / 2^(G.induce U).edgeSet.ncard

lemma induced_law (G : SimpleGraph (Fin n)) (U : Set (Fin n)) :
    pr G (fun F => (F.induce U).Connected) = localRel G U := by
  have ha := only_count G U (fun _ => True)
  simp only [true_and,and_true,all_subgraphs_card] at ha
  have hb := only_count G U SimpleGraph.Connected
  have hh := independent (G:=G) (area_dep U SimpleGraph.Connected) (only_dep U)
    disjoint_compl_right
  change ways G (fun F => (F.induce U).Connected ∧ onlyIn U F)=connCount (G.induce U) at hb
  unfold pr at hh
  rw [ha,hb,Nat.cast_pow,Nat.cast_ofNat] at hh
  unfold pr localRel
  field_simp at hh ⊢
  linarith

def cell (c : Fin n → Fin k) (i : Fin k) := {x | c x=i}

def whole (c : Fin n → Fin k) (i : Fin k) (F : SimpleGraph (Fin n)) :=
  (F.induce (cell c i)).Connected

def intern (G : SimpleGraph (Fin n)) (c : Fin n → Fin k) : SimpleGraph (Fin n) where
  Adj i j := G.Adj i j ∧ c i=c j
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma cell_law (G : SimpleGraph (Fin n)) (c : Fin n → Fin k) (i : Fin k) :
    pr (intern G c) (whole c i) = localRel G (cell c i) := by
  have he : (intern G c).induce (cell c i) = G.induce (cell c i) := by
    ext x y
    exact ⟨fun h => h.1,fun h => ⟨h,(show c x=i from x.property).trans
      (show c y=i from y.property).symm⟩⟩
  unfold whole
  rw [induced_law,localRel,he,localRel]

lemma apart_cells {i j : Fin k} (h : i≠j) :
    Disjoint (area (cell c i)) (area (cell c j)) := by
  apply Set.disjoint_left.mpr
  intro e
  induction e using Sym2.inductionOn with
  | _ a b =>
    intro hi hj
    exact h ((show c a=i from (area_pair.mp hi).1).symm.trans (area_pair.mp hj).1)

theorem cells_product (G : SimpleGraph (Fin n)) (c : Fin n → Fin k) :
    pr (intern G c) (fun F => ∀ i, whole c i F) = ∏ i, localRel G (cell c i) := by
  have hh := all_prob (intern G c) Finset.univ (whole c) (fun i => area (cell c i))
    (fun i _ => area_dep _ SimpleGraph.Connected) (fun _ _ _ _ h => apart_cells h)
  simpa only [Finset.mem_univ,forall_const,cell_law] using hh

#print axioms induced_law
#print axioms cell_law
#print axioms cells_product
end OMA.S_half_connected_spanning_subgraphs.Opposite
