import Subdivision

/-! One common weight for all optional labels. Multiple labels
give an exact lattice of activities. Liuning Peng with OpenAI Codex (GPT-6). -/
noncomputable section
namespace ForestStability.SeriesWords
open ForestWords ForestWords.Four

variable {W : Type}

lemma dup (z : ℝ) (l q : List (Edge W)) (e : Edge W)
    (hm : lab e ∈ ForestWords.edgeSet q) : evalL z l (e::q) = 0 := by
  induction l generalizing q with
  | nil => rw [evalL,duplicate [] q e hm,Nat.cast_zero]
  | cons a l ih =>
    have ha : lab e ∈ ForestWords.edgeSet (a::q) := by rw [headEdge]; exact Set.mem_insert_of_mem _ hm
    rw [evalL,perm z l (List.Perm.swap e a q),ih q hm,ih _ ha,mul_zero,add_zero]

variable [Fintype W] [DecidableEq W]

lemma increment (w : Sym2 W → ℝ) (Q : Set (Sym2 W)) (g : Sym2 W)
    (ng : ¬g.IsDiag) (nq : g ∉ Q) (z : ℝ) :
    wZ (Function.update w g (w g+z)) Q = wZ w Q + z*wZ w (insert g Q) := by
  have h := wZ_update_single w Q g ng nq (w g)
  rw [Function.update_eq_self,wZ_update_mem_eq _ _ _ (Set.mem_insert _ _) 0] at h
  rw [wZ_update_single w Q g ng nq,wZ_update_mem_eq _ _ _ (Set.mem_insert _ _) 0]
  linarith only [h]

def total (z : ℝ) (l : List (Edge W)) : Sym2 W → ℝ := fun g => z*many l g

omit [Fintype W] in
lemma totalCons (z : ℝ) (l : List (Edge W)) (e : Edge W) :
    total z (e::l) =
      Function.update (total z l) (lab e) (total z l (lab e)+z) := by
  ext k
  by_cases h : k = lab e
  · subst k
    simp [total,manyCons,mul_add]
  simp [total,manyCons,h]

theorem representation (z : ℝ) (l : List (Edge W)) (nl : proper l)
    (q : List (Edge W)) (hq : clean q) :
    evalL z l q = wZ (total z l) (ForestWords.edgeSet q) := by
  induction l generalizing q with
  | nil =>
    have eq : total z ([] : List (Edge W)) = many [] := by ext; simp [total,many]
    rw [evalL,eq]
    exact labelled_sum [] (by simp) q hq
  | cons e l ih =>
    have el := nl _ (List.mem_cons_self ..)
    have ll : proper l := fun _ h => nl _ (List.mem_cons_of_mem _ h)
    rw [evalL,totalCons,ih ll q hq]
    by_cases mem : lab e ∈ ForestWords.edgeSet q
    · rw [dup _ _ _ _ mem,mul_zero,add_zero,wZ_update_mem_eq _ _ _ mem]
    have cn : clean (e::q) := by
      refine ⟨?_,List.nodup_cons.mpr ⟨mem,hq.2⟩⟩
      intro i h
      rcases List.mem_cons.mp h with rfl|k
      · exact el
      exact hq.1 i k
    have nd : ¬ (lab e).IsDiag := by simp [lab,el]
    rw [ih ll (e::q) cn,headEdge,increment _ _ _ nd mem]

theorem lattice {z : ℝ} (az : At z) (w : Sym2 W → ℝ) (nw : natural w)
    (e f : Edge W) (cl : clean [e,f]) :
    0 ≤ gap (fun k => z*w k) (lab e) (lab f) := by
  obtain ⟨l,nl,agree⟩ := realize w nw
  have ce : clean [e] := by
    refine ⟨?_,by simp⟩
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact cl.1 _ (by simp)
  have cf : clean [f] := ⟨fun _ ha => cl.1 _ (List.mem_cons_of_mem _ ha), by simp⟩
  have c0 : clean ([] : List (Edge W)) := by simp [clean]
  have cv (q : List (Edge W)) (hc : clean q) :
      evalL z l q = wZ (fun k => z*w k) (ForestWords.edgeSet q) :=
    (representation z l nl q hc).trans
      (weight_agree (fun g hg => congrArg (z*·) (agree g hg)) _)
  have k := az W l e f nl cl
  rw [cv _ c0,cv _ cl,cv _ ce,cv _ cf] at k
  have o : ForestWords.edgeSet ([] : List (Edge W)) = ∅ := by ext; simp [ForestWords.edgeSet]
  have u (x : Edge W) : ForestWords.edgeSet [x] = {lab x} := by ext; simp [ForestWords.edgeSet]
  rw [headEdge e [f],u,u,o] at k
  exact sub_nonneg.mpr k
end ForestStability.SeriesWords
