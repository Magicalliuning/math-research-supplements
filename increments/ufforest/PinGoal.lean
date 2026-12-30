import RootApply
import WireTests

namespace ForestWords.Four
open SimpleGraph
variable {V : Type} [Fintype V]

lemma pickList {G : SimpleGraph V} {B : Set (Sym2 V)} (h : B ⊆ G.edgeSet) :
    ∃ l : List (Edge V), ForestWords.edgeSet l = B ∧ clean l := by
  classical
  have hp (e : Sym2 V) : ∃ x : Edge V, lab x = e := by
    induction e using Sym2.ind with | _ a b => exact ⟨(a,b),rfl⟩
  choose f hf using hp
  let l := B.toFinset.toList.map f
  have eq : l.map lab = B.toFinset.toList := by
    unfold l
    rw [List.map_map,show lab ∘ f = id by funext x; exact hf x,List.map_id]
  have set : ForestWords.edgeSet l = B := by ext x; simp [ForestWords.edgeSet,eq]
  refine ⟨l,set,?_,eq.symm ▸ B.toFinset.nodup_toList⟩
  intro e he
  have hm : lab e ∈ ForestWords.edgeSet l := List.mem_map.mpr ⟨e,he,rfl⟩
  rw [set] at hm
  exact (G.mem_edgeSet.mp (h hm)).ne

lemma actualBackground (G : SimpleGraph V) (a b c d : V)
    (he : s(a,b) ∈ G.edgeSet) (hf : s(c,d) ∈ G.edgeSet)
    (ne : s(a,b) ≠ s(c,d)) (dis : ∀ w ∈ s(a,b), w ∉ s(c,d)) :
    ∃ (p : Port → V) (l : List (Edge V)), Function.Injective p ∧
      p 0 = a ∧ p 1 = b ∧ p 2 = c ∧ p 3 = d ∧
      ForestWords.edgeSet l = G.edgeSet \ {s(a,b),s(c,d)} ∧ clean (marks p ++ l) := by
  let p : Port → V := ![a,b,c,d]
  have ab := (G.mem_edgeSet.mp he).ne
  have cd := (G.mem_edgeSet.mp hf).ne
  have ac : a ≠ c := fun k => dis a (Sym2.mem_mk_left _ _) (k ▸ Sym2.mem_mk_left _ _)
  have ad : a ≠ d := fun k => dis a (Sym2.mem_mk_left _ _) (k ▸ Sym2.mem_mk_right _ _)
  have bc : b ≠ c := fun k => dis b (Sym2.mem_mk_right _ _) (k ▸ Sym2.mem_mk_left _ _)
  have bd : b ≠ d := fun k => dis b (Sym2.mem_mk_right _ _) (k ▸ Sym2.mem_mk_right _ _)
  have inj : Function.Injective p := by
    intro x y h
    fin_cases x <;> fin_cases y <;> first | rfl | exact (ab h).elim | exact (ab h.symm).elim | exact (cd h).elim | exact (cd h.symm).elim | exact (ac h).elim | exact (ac h.symm).elim | exact (ad h).elim | exact (ad h.symm).elim | exact (bc h).elim | exact (bc h.symm).elim | exact (bd h).elim | exact (bd h.symm).elim
  obtain ⟨l,eq,hs⟩ := pickList (G := G) (B := G.edgeSet \ {s(a,b),s(c,d)}) Set.sdiff_subset
  refine ⟨p,l,inj,rfl,rfl,rfl,rfl,eq,?_,?_⟩
  · intro e h
    change e ∈ (a,b)::(c,d)::l at h
    simp only [List.mem_cons] at h
    rcases h with rfl|rfl|k
    · exact ab
    · exact cd
    exact hs.1 _ k
  · have no1 : s(a,b) ∉ l.map lab := by
      change s(a,b) ∉ ForestWords.edgeSet l
      simp [eq]
    have no2 : s(c,d) ∉ l.map lab := by
      change s(c,d) ∉ ForestWords.edgeSet l
      simp [eq]
    change (s(a,b)::s(c,d)::l.map lab).Nodup
    exact List.nodup_cons.mpr ⟨by simp [no1,ne],List.nodup_cons.mpr ⟨no2,hs.2⟩⟩

def reducedGap (x : Fin 12 → ℤ) := x 10*x 9-x 3*x 11

theorem signIdentity (x : Vec) :
    reducedGap (compact x) = x 13 ^ 2 * defect x := by
  change (x 13*x 1-x 7*x 11)*(x 13*x 6-x 9*x 11) -
    x 11*(x 13^2*x 0-x 13*x 9*x 1-x 13*x 7*x 6+x 7*x 9*x 11) =
    x 13^2*(x 1*x 6-x 0*x 11)
  ring

def Attained (z : Fin 12 → ℤ) :=
  ∃ (V : Type) (_ : Fintype V) (p : Port → V) (l : List (Edge V)),
    Function.Injective p ∧ clean (marks p ++ l) ∧ compact (signature p l) = z

theorem disjointSign (h : ∀ z, Attained z → 0 ≤ reducedGap z) :
    OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro V _ G e f _ he hf ne dis _ _ _
  apply ForestRoots.blockedOfSign G e f he hf ne
  induction e using Sym2.ind with | _ a b =>
  induction f using Sym2.ind with | _ c d =>
  obtain ⟨p,l,hp,pa,pb,pc,pd,eq,cl⟩ := actualBackground G a b c d he hf ne dis
  have k := h _ ⟨V,inferInstance,p,l,hp,cl,rfl⟩
  rw [signIdentity] at k
  have hh := nonneg_of_mul_nonneg_right k (pow_pos (topPositive hp l) 2)
  rw [realDefect p l cl,pa,pb,pc,pd,eq] at hh
  have h0 : ForestWords.edgeSet ([] : List (Edge V)) = ∅ := by ext; simp [ForestWords.edgeSet]
  have h1 (x y : V) : ForestWords.edgeSet [(x,y)] = {s(x,y)} := by
    ext; simp [ForestWords.edgeSet,lab]
  rw [headEdge (a,b) [(c,d)],h0,h1 a b,h1 c d,sub_nonneg] at hh
  exact hh

theorem sameCycle (h : ∀ z, Attained z → 0 ≤ reducedGap z) :
    OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1.H2 :=
  OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1.main
    ForestRoots.commonEnd (disjointSign h)
end ForestWords.Four
