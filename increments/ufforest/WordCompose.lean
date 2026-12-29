import WordEval

namespace ForestWords
open scoped Classical
variable {V : Type}

noncomputable def score (R : Reln V) (l w : List (Edge V)) :=
  branch R (fun S => force S w) l

lemma score_nil (R : Reln V) (w : List (Edge V)) : score R [] w = force R w := rfl

lemma score_cons (R : Reln V) (e : Edge V) (l w : List (Edge V)) :
    score R (e::l) w = score R l w + if R e.1 e.2 then 0 else score (glue R e) l w := by
  unfold score
  rw [branch]

/-- A probe can be moved through any list of optional edges. -/
lemma force_first {R : Reln V} (h : Equivalence R) (l : List (Edge V)) (e : Edge V)
    (w : List (Edge V)) :
    score R l (e::w) = if R e.1 e.2 then 0 else score (glue R e) l w := by
  induction l generalizing R with
  | nil => rw [score_nil,force,score_nil]
  | cons f l ih =>
    rw [score_cons,ih h,ih (glue_equiv h f),score_cons,joinComm h f e]
    have k := switch R h e f
    split_ifs <;> first | rfl | omega | tauto

/-- Splitting on an optional edge requires no knowledge of the interior. -/
lemma optional {R : Reln V} (h : Equivalence R) (l : List (Edge V)) (e : Edge V)
    (w : List (Edge V)) :
    score R (e::l) w = score R l w + score R l (e::w) := by
  rw [score_cons,force_first h]

theorem score_perm {R : Reln V} (h : Equivalence R) (l : List (Edge V))
    {v w : List (Edge V)} (p : v.Perm w) : score R l v = score R l w := by
  induction l generalizing R with
  | nil => exact force_perm h p
  | cons e l ih => rw [score_cons,score_cons,ih h,ih (glue_equiv h e)]

theorem perm_optional {R : Reln V} (h : Equivalence R) (w : List (Edge V))
    {l k : List (Edge V)} (p : l.Perm k) : score R l w = score R k w := by
  induction p generalizing R w with
  | nil => rfl
  | cons e _ ih => rw [score_cons,score_cons,ih h,ih (glue_equiv h e)]
  | swap x y l =>
    rw [optional h,optional h l x,optional h l x,optional h _ x,optional h l y,optional h l y,
      score_perm h l (List.Perm.swap x y w)]
    omega
  | trans _ _ ih ik => exact (ih h _).trans (ik h _)

theorem observable {I W : Type} {R : Reln V} {S : Reln W}
    (h : Equivalence R) (g : Equivalence S) (p : I → V) (q : I → W)
    (l : List (Edge V)) (k : List (Edge W))
    (agree : ∀ w : List (Edge I), score R l (w.map (send p)) = score S k (w.map (send q)))
    (ext w : List (Edge I)) :
    score R (ext.map (send p) ++ l) (w.map (send p)) =
      score S (ext.map (send q) ++ k) (w.map (send q)) := by
  induction ext generalizing w with
  | nil => exact agree w
  | cons a ext ih =>
    rw [List.map_cons,List.map_cons,List.cons_append,List.cons_append,optional h,optional g]
    exact congrArg₂ (·+·) (ih w) (ih (a::w))

end ForestWords
