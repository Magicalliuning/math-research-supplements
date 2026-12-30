import PinGoal

/-! The ambient simple graph statement and the attained signature criterion. -/
namespace ForestWords.Four
open SimpleGraph OMA.S_opg_negative_association_in_uniform_forests
open OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1_H2_R1
variable {V : Type} [Fintype V]

def GraphSign (G : SimpleGraph V) (e f : Sym2 V) : Prop :=
    numForests G {e,f} * numForests G ∅ ≤ numForests G {e} * numForests G {f}

lemma graphSign_iff (G : SimpleGraph V) (e f : Sym2 V) (he : e ∈ G.edgeSet)
    (hf : f ∈ G.edgeSet) (hne : e ≠ f) :
    GraphSign G e f ↔
      let B := G.edgeSet \ {e,f}
      let z := fun Q : Set (Sym2 V) => ((live Q B).ncard : ℤ)
      z ∅ * z {e,f} ≤ z {e} * z {f} := by
  let Z := fun (Q C : Set (Sym2 V)) =>
      ({F : Set (Sym2 V) | F ⊆ C ∧ (fromEdgeSet (Q ∪ F)).IsAcyclic}.ncard : ℤ)
  let B := G.edgeSet \ {e,f}
  have ie : insert e (∅ : Set (Sym2 V)) = {e} := by ext; simp
  have jf : insert f (∅ : Set (Sym2 V)) = {f} := by ext; simp
  have heq : (G.edgeSet \ {e}) \ {f} = B := by ext; simp [B]; tauto
  have hfq : (G.edgeSet \ {f}) \ {e} = B := by ext; simp [B]; tauto
  have ee := splitCount ({e} : Set (Sym2 V)) (G.edgeSet \ {e}) f
    ⟨hf,by simpa using hne.symm⟩
  have ff := splitCount ({f} : Set (Sym2 V)) (G.edgeSet \ {f}) e
    ⟨he,by simpa using hne⟩
  have zz := splitCount (∅ : Set (Sym2 V)) G.edgeSet e he
  have tt := splitCount (∅ : Set (Sym2 V)) (G.edgeSet \ {e}) f
    ⟨hf,by simpa using hne.symm⟩
  have pair : insert f ({e} : Set (Sym2 V)) = {e,f} := Set.pair_comm f e
  dsimp only at ee ff zz tt
  rw [heq,pair] at ee
  rw [hfq] at ff
  rw [heq,jf] at tt
  rw [ie] at zz
  have cast : GraphSign G e f ↔
      (numForests G {e,f} : ℤ)*numForests G ∅ ≤
        (numForests G {e} : ℤ)*numForests G {f} := by
    unfold GraphSign
    norm_cast
  rw [cast]
  change (numForests G {e,f} : ℤ)*numForests G ∅ ≤
    (numForests G {e} : ℤ)*numForests G {f} ↔ Z ∅ B * Z {e,f} B ≤ Z {e} B * Z {f} B
  rw [initialCount G {e,f} (Set.insert_subset he (Set.singleton_subset_iff.mpr hf)),initialCount G ∅ (Set.empty_subset _),
    initialCount G {e} (Set.singleton_subset_iff.mpr he),initialCount G {f} (Set.singleton_subset_iff.mpr hf)]
  dsimp only
  rw [Set.sdiff_empty,zz,tt,ee,ff]
  change Z {e,f} B * ((Z ∅ B + Z {f} B) + (Z {e} B + Z {e,f} B)) ≤
    (Z {e} B + Z {e,f} B) * (Z {f} B + Z {e,f} B) ↔
    Z ∅ B * Z {e,f} B ≤ Z {e} B * Z {f} B
  constructor <;> intro h <;> linarith only [h]

end ForestWords.Four
