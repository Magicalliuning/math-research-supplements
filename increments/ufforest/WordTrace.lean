import WordMachine

namespace ForestWords
open scoped Classical
variable {V W I : Type}

noncomputable def run (R : Reln V) : List (Edge V) → Option (Reln V)
  | [] => some R
  | e :: w => if R e.1 e.2 then none else run (glue R e) w

lemma runEqv {R S : Reln V} {l : List (Edge V)}
    (h : Equivalence R) (k : run R l = some S) : Equivalence S := by
  induction l generalizing R with
  | nil => exact (Option.some.inj k : R = S) ▸ h
  | cons e l ih =>
    rw [run] at k
    split at k
    · contradiction
    exact ih (glue_equiv h e) k

lemma success {R S : Reln V} {l : List (Edge V)}
    (k : run R l = some S) (w : List (Edge V)) :
    force R (l ++ w) = force S w := by
  induction l generalizing R with
  | nil => rw [List.nil_append, (Option.some.inj k : R = S)]
  | cons e l ih =>
    rw [run] at k
    rw [List.cons_append,force]
    split
    next h => rw [if_pos h] at k; contradiction
    next h => rw [if_neg h] at k; exact ih k

lemma failure {R : Reln V} {l : List (Edge V)}
    (k : run R l = none) (w : List (Edge V)) :
    force R (l ++ w) = 0 := by
  induction l generalizing R with
  | nil => simp [run] at k
  | cons e l ih =>
    rw [run] at k
    rw [List.cons_append,force]
    split
    · rfl
    next h => rw [if_neg h] at k; exact ih k

lemma contract {R S : Reln V} {l : List (Edge V)} (h : Equivalence R)
    (k : run R l = some S) (optionalEdges probes : List (Edge V)) :
    score R optionalEdges (l ++ probes) = score S optionalEdges probes := by
  induction l generalizing R with
  | nil => rw [List.nil_append, (Option.some.inj k : R = S)]
  | cons e l ih =>
    rw [run] at k
    rw [List.cons_append,force_first h]
    split
    next p => rw [if_pos p] at k; contradiction
    next p => rw [if_neg p] at k; exact ih (glue_equiv h e) k

lemma contractFail {R : Reln V} {l : List (Edge V)} (h : Equivalence R)
    (k : run R l = none) (optionalEdges probes : List (Edge V)) :
    score R optionalEdges (l ++ probes) = 0 := by
  induction l generalizing R with
  | nil => simp [run] at k
  | cons e l ih =>
    rw [run] at k
    rw [List.cons_append,force_first h]
    split
    · rfl
    next p => rw [if_neg p] at k; exact ih (glue_equiv h e) k

lemma eqEquiv : Equivalence (@Eq V) := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩

def inside (A : Set V) (l : List (Edge V)) := ∀ e ∈ l, e.1 ∈ A ∧ e.2 ∈ A

def localEq (A : Set V) (R S : Reln V) := ∀ x ∈ A, ∀ y ∈ A, R x y ↔ S x y

lemma localEq.glueOn {A : Set V} {R S : Reln V} (h : localEq A R S)
    {e : Edge V} (he : e.1 ∈ A ∧ e.2 ∈ A) : localEq A (glue R e) (glue S e) := by
  intro x hx y hy
  unfold glue
  rw [h _ hx _ hy,h _ hx _ he.1,h _ he.2 _ hy,h _ hx _ he.2,h _ he.1 _ hy]

lemma localEq.scoreOn {A : Set V} {R S : Reln V} (h : localEq A R S)
    {l : List (Edge V)} (hl : inside A l) : score R l [] = score S l [] := by
  induction l generalizing R S with
  | nil => rfl
  | cons e l ih =>
    have he := hl e (by simp)
    have tl : inside A l := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [score_cons,score_cons,ih h tl,ih (h.glueOn he) tl]
    by_cases r : R e.1 e.2
    · rw [if_pos r,if_pos ((h _ he.1 _ he.2).mp r)]
    · rw [if_neg r,if_neg (mt ((h _ he.1 _ he.2).mpr) r)]

lemma run_support {A : Set V} {l : List (Edge V)} (hl : inside A l)
    {R S : Reln V} (kr : ∀ x y, R x y → x = y ∨ x ∈ A ∧ y ∈ A)
    (k : run R l = some S) : ∀ x y, S x y → x = y ∨ x ∈ A ∧ y ∈ A := by
  induction l generalizing R with
  | nil => rw [← (Option.some.inj k : R = S)]; exact kr
  | cons e l ih =>
    rw [run] at k
    split at k
    · contradiction
    have he := hl e (by simp)
    apply ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) _ k
    rintro x y (h|⟨u,v⟩|⟨u,v⟩)
    · exact kr x y h
    · exact Or.inr ⟨(kr _ _ u).elim (fun t => t.symm ▸ he.1) And.left,
        (kr _ _ v).elim (fun t => t ▸ he.2) And.right⟩
    · exact Or.inr ⟨(kr _ _ u).elim (fun t => t.symm ▸ he.2) And.left,
        (kr _ _ v).elim (fun t => t ▸ he.1) And.right⟩

lemma pullEq (p : I → V) (inj : Function.Injective p) : pull p Eq = Eq := by
  funext i j
  exact propext inj.eq_iff

lemma runMap (p : I → V) {l : List (Edge I)} {R : Reln V} {T : Reln I}
    (k : run (pull p R) l = some T) :
    ∃ S, run R (l.map (send p)) = some S ∧ pull p S = T := by
  induction l generalizing R with
  | nil => exact ⟨R,rfl,Option.some.inj k⟩
  | cons e l ih =>
    rw [run] at k
    split at k
    · contradiction
    next h =>
      rw [List.map_cons,run,if_neg (show ¬R (send p e).1 (send p e).2 from h)]
      exact ih (R := glue R (send p e)) k

/-- Replacing a forced exterior by any spanning forest of its terminal
partition preserves counts on the other side of the interface. -/
theorem replace {A B : Set V} {p : I → V} (inj : Function.Injective p)
    (right : ∀ i, p i ∈ B) (inter : ∀ x ∈ A, x ∈ B → ∃ i, p i = x)
    {l w : List (Edge V)} (hL : inside A l) (hW : inside B w)
    {R : Reln V} (hr : run Eq w = some R)
    {t : List (Edge I)} (ht : run Eq t = some (pull p R)) :
    score Eq l w = score Eq l (t.map (send p)) := by
  have ht' : run (pull p Eq) t = some (pull p R) := by rw [pullEq p inj]; exact ht
  obtain ⟨S,hs,eq⟩ := runMap p ht'
  have hm : inside B (t.map (send p)) := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨right _,right _⟩
  have r := run_support hW (fun _ _ h => Or.inl h) hr
  have s := run_support hm (fun _ _ h => Or.inl h) hs
  have same : localEq A R S := by
    intro x hx y hy
    by_cases xy : x = y
    · subst y
      exact iff_of_true ((runEqv eqEquiv hr).refl _) ((runEqv eqEquiv hs).refl _)
    by_cases b : x ∈ B ∧ y ∈ B
    · obtain ⟨i,rfl⟩ := inter _ hx b.1
      obtain ⟨j,rfl⟩ := inter _ hy b.2
      change pull p R i j ↔ pull p S i j
      rw [eq]
    · exact iff_of_false (fun h => b ((r x y h).resolve_left xy))
        (fun h => b ((s x y h).resolve_left xy))
  simpa using (contract eqEquiv hr l []).trans ((same.scoreOn hL).trans
    (contract eqEquiv hs l []).symm)

end ForestWords
