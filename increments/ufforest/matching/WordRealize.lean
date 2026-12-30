import ProjectedMatching
import WordBase
/-! Weighted counts for a list of optional edges, retaining repeated labels.
Liuning Peng, developed with OpenAI Codex (GPT-6). -/
namespace ForestStability
open SimpleGraph ForestWords
open scoped Classical
variable {W : Type} [Fintype W] [DecidableEq W]

def many (l : List (Edge W)) (g : Sym2 W) : ℝ := (l.map lab).count g

omit [Fintype W] in
lemma manyCons (l : List (Edge W)) (e : Edge W) :
    many (e::l) = Function.update (many l) (lab e) (many l (lab e) + 1) := by
  ext k
  by_cases h : k = lab e
  · subst k; simp [many]
  simp [many,h,Ne.symm h]

omit [Fintype W] [DecidableEq W] in
lemma duplicate (l q : List (Edge W)) (e : Edge W) (hm : lab e ∈ ForestWords.edgeSet q) :
    score Eq l (e::q) = 0 := by
  obtain ⟨u,hu,eq⟩ := List.mem_map.mp hm
  obtain ⟨s,t,rfl⟩ := List.append_of_mem hu
  have hperm : (e :: (s ++ u :: t)).Perm (e :: u :: (s ++ t)) :=
    List.Perm.cons _ List.perm_middle
  rw [score_perm eqEquiv l hperm,force_first eqEquiv,force_first (glue_equiv eqEquiv _)]
  have linked : glue Eq e u.1 u.2 := by
    rcases Sym2.eq_iff.mp eq with h|h
    · exact Or.inr (Or.inl ⟨h.1,h.2.symm⟩)
    exact Or.inr (Or.inr ⟨h.1,h.2.symm⟩)
  rw [if_pos linked]; simp

theorem labelled_sum (l : List (Edge W)) (nl : ∀ e ∈ l, e.1 ≠ e.2)
    (q : List (Edge W)) (hq : clean q) :
    (score Eq l q : ℝ) = wZ (many l) (ForestWords.edgeSet q) := by
  induction l generalizing q with
  | nil =>
    have z : many ([] : List (Edge W)) = fun _ => 0 := by ext; simp [many]
    have cl : clean (q ++ []) := by simpa using hq
    rw [simpleScore _ _ cl,z,wZ_zero]
    have empty : ForestWords.edgeSet ([] : List (Edge W)) = ∅ := by ext; simp [ForestWords.edgeSet]
    rw [empty]
    exact mass_empty _
  | cons e l ih =>
    have el := nl _ (List.mem_cons_self ..)
    have ll : ∀ f ∈ l, f.1 ≠ f.2 := fun _ h => nl _ (List.mem_cons_of_mem _ h)
    rw [optional eqEquiv,manyCons,Nat.cast_add,ih ll q hq]
    by_cases mem : lab e ∈ ForestWords.edgeSet q
    · rw [duplicate _ _ _ mem,Nat.cast_zero,add_zero,wZ_update_mem_eq _ _ _ mem]
    have cn : clean (e::q) := by
      refine ⟨?_,List.nodup_cons.mpr ⟨mem,hq.2⟩⟩
      intro i h
      rcases List.mem_cons.mp h with rfl|k
      · exact el
      exact hq.1 i k
    have nd : ¬ (lab e).IsDiag := by simp [lab,el]
    rw [ih ll (e::q) cn,headEdge,wZ_bump _ _ _ nd mem]

lemma realize (w : Sym2 W → ℝ) (nw : natural w) :
    ∃ l : List (Edge W), (∀ e ∈ l, e.1 ≠ e.2) ∧ ∀ g, ¬g.IsDiag → many l g = w g := by
  classical
  suffices ∀ S : Finset (Sym2 W), ∃ l : List (Edge W), (∀ e ∈ l, e.1 ≠ e.2) ∧
      ∀ g, ¬g.IsDiag → many l g = if g ∈ S then w g else 0 by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp [many]⟩
  | @insert g S hs ih =>
    obtain ⟨l,hn,h⟩ := ih
    induction g using Sym2.ind with | _ x y =>
    by_cases xy : x = y
    · refine ⟨l,hn,?_⟩
      intro k nk
      have ne : k ≠ s(x,y) := fun e => nk (by simp [e,xy])
      simp [h _ nk,ne]
    obtain ⟨n,eq⟩ := nw s(x,y)
    refine ⟨List.replicate n (x,y) ++ l,?_,?_⟩
    · intro e he
      rcases List.mem_append.mp he with left|right
      · obtain rfl := (List.mem_replicate.mp left).2
        exact xy
      exact hn _ right
    intro k nk
    rw [many,List.map_append,List.map_replicate,List.count_append,Nat.cast_add]
    change ((List.replicate n s(x,y)).count k : ℝ) + many l k = _
    rw [h _ nk]
    by_cases e : k = s(x,y)
    · subst k; simp [hs,eq]
    · simp [e,Ne.symm e,List.count_replicate]

lemma weight_agree {w r : Sym2 W → ℝ} (h : ∀ e, ¬ e.IsDiag → w e = r e) (Q : Set (Sym2 W)) :
    wZ w Q = wZ r Q := by
  unfold wZ
  refine Finset.sum_congr rfl fun F _ => ?_
  split_ifs with m
  · exact Finset.prod_congr rfl fun g hg => h _ (m.1 g hg).1
  rfl

end ForestStability
