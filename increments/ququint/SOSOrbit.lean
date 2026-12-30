import SOSGrid

/-! Disjoint sign and swap orbits of the checked rectangles.
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6). -/
open OMA.S_two_ququint_maximal_stabilizer_entropy
namespace QuquintSOS

def increasing : List ℕ → Bool
  | [] => true
  | [_] => true
  | x::y::xs => decide (x<y) && increasing (y::xs)

lemma increasing_nodup (l : List ℕ) (h : increasing l = true) :
    l.Nodup := by
  suffices e : l.Pairwise (· < ·) from e.imp (fun a => ne_of_lt a)
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [increasing,Bool.and_eq_true,decide_eq_true_eq] at h
      have hq := ih h.2
      apply List.pairwise_cons.mpr
      refine ⟨?_,hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|ha
      · exact h.1
      · exact h.1.trans ((List.pairwise_cons.mp hq).1 _ ha)

def label (p : F2 × F2) := num p.1 * 25 + num p.2

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
theorem nodup : (rows.flatMap orbit).Nodup := by
  let l := (rows.flatMap orbit).map label
  have hs : increasing (sortByKey id 60 l) = true := by decide +kernel
  have hn := increasing_nodup _ hs
  have h : l.Nodup := (sort_perm id 60 l).nodup_iff.mp hn
  exact List.Nodup.of_map _ h

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
theorem inside : ∀ t ∈ rows.flatMap orbit, t.1 ≠ 0 ∧ t.2 ≠ 0 := by
  have h : ∀ r ∈ rows, loc r.u ≠ 0 ∧ loc r.w ≠ 0 := by decide +kernel
  intro t ht
  obtain ⟨r,hr,e⟩ := List.mem_flatMap.mp ht
  obtain ⟨a,b⟩ := h r hr
  have good (x y : F2) (hx : x ≠ 0) (hy : y ≠ 0) (g : t ∈ signs x y) :
      t.1 ≠ 0 ∧ t.2 ≠ 0 := by
    simp only [signs,List.mem_cons,List.not_mem_nil,or_false] at g
    rcases g with rfl|rfl|rfl|rfl <;> simp [hx,hy]
  unfold orbit at e
  dsimp only at e
  split at e
  · exact good _ _ a b e
  · rcases List.mem_append.mp e with l|k
    · exact good _ _ a b l
    · exact good _ _ b a k

end QuquintSOS
