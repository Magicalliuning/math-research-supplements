import FourFrame
namespace ForestWords.Four
variable {V : Type} {p : Port → V} {l k w : List (Edge V)} {A B : Set V}

lemma sides (inj : Function.Injective p) (right : ∀ i, p i ∈ B)
    (inter : ∀ x ∈ A, x ∈ B → ∃ i, p i = x)
    (hl : inside A l) (hk : inside A k) (agreement : agree p l k)
    (hw : inside B w) :
    score Eq l w = score Eq k w := by
  cases hr : run Eq w with
  | none =>
    have zl := contractFail eqEquiv hr l []
    have zk := contractFail eqEquiv hr k []
    simpa using zl.trans zk.symm
  | some R =>
    obtain ⟨i,hi⟩ := cover (pullEqv p (runEqv eqEquiv hr))
    have t : run Eq (rep i) = some (pull p R) := by rw [hi,runRep]
    rw [replace inj right inter hl hw hr t,replace inj right inter hk hw hr t]
    exact recover p agreement i

theorem attach (inj : Function.Injective p) (right : ∀ i, p i ∈ B)
    (inter : ∀ x ∈ A, x ∈ B → ∃ i, p i = x)
    (hl : inside A l) (hk : inside A k) (agreement : agree p l k)
    {t : List (Edge V)} (ht : inside B t) (hw : inside B w) :
    score Eq (t ++ l) w = score Eq (t ++ k) w := by
  induction t generalizing w with
  | nil => exact sides inj right inter hl hk agreement hw
  | cons e t ih =>
    have rest : inside B t := fun x hx => ht x (List.mem_cons_of_mem _ hx)
    have more : inside B (e::w) := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · exact ht _ (by simp)
      exact hw _ h
    rw [List.cons_append,List.cons_append,optional eqEquiv,optional eqEquiv,
      ih rest hw,ih rest more]

lemma sendInside (right : ∀ i, p i ∈ B) (w : Probe) : inside B (w.map (send p)) := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact ⟨right _,right _⟩

theorem closed (inj : Function.Injective p) (right : ∀ i, p i ∈ B)
    (inter : ∀ x ∈ A, x ∈ B → ∃ i, p i = x)
    (hl : inside A l) (hk : inside A k) (agreement : agree p l k)
    {t : List (Edge V)} (ht : inside B t) : agree p (t ++ l) (t ++ k) :=
  fun _ => attach inj right inter hl hk agreement ht (sendInside right _)

theorem fourCells (inj : Function.Injective p) (right : ∀ i, p i ∈ B)
    (inter : ∀ x ∈ A, x ∈ B → ∃ i, p i = x)
    (hl : inside A l) (hk : inside A k) (agreement : agree p l k)
    {t : List (Edge V)} (ht : inside B t) (e f : Edge Port) :
    let eval := fun z : List (Edge V) =>
      (score Eq z [],score Eq z [send p e],score Eq z [send p f],score Eq z [send p e,send p f])
    eval (t ++ l) = eval (t ++ k) := by
  have h (w : Probe) := attach inj right inter hl hk agreement ht (sendInside right w)
  exact Prod.ext (h []) (Prod.ext (h [e]) (Prod.ext (h [f]) (h [e,f])))

theorem agree_iff (inj : Function.Injective p) :
    agree p l k ↔ ∀ w : Probe, score Eq l (w.map (send p)) = score Eq k (w.map (send p)) := by
  constructor
  · intro h w
    exact sides (A := Set.univ) (B := Set.range p) inj (fun i => ⟨i,rfl⟩)
      (fun _ _ h => h) (fun _ _ => ⟨trivial,trivial⟩) (fun _ _ => ⟨trivial,trivial⟩) h
      (sendInside (p := p) (B := Set.range p) (fun i => ⟨i,rfl⟩) w)
  · exact fun h i => h (rep i.castSucc)

/-- Recover every forced observation using only counts of optional extensions.
Edges here are labelled and may be parallel. -/
theorem optional_iff (inj : Function.Injective p) :
    agree p l k ↔ ∀ t : Probe, score Eq (t.map (send p) ++ l) [] =
      score Eq (t.map (send p) ++ k) [] := by
  rw [agree_iff inj]
  constructor
  · intro h t
    exact observable eqEquiv eqEquiv p p l k h t []
  · intro h w
    suffices ∀ t : Probe, score Eq (t.map (send p) ++ l) (w.map (send p)) =
        score Eq (t.map (send p) ++ k) (w.map (send p)) from this []
    induction w with
    | nil => exact h
    | cons e w ih =>
      intro t
      have j := ih (e::t)
      rw [List.map_cons,List.cons_append,List.cons_append,optional eqEquiv,
        optional eqEquiv,ih t] at j
      exact Nat.add_left_cancel j

variable [Fintype V]

/-- Replacement theorem for actual simple graph edge subsets. -/
theorem realCounts (inj : Function.Injective p) (right : ∀ i, p i ∈ B)
    (inter : ∀ x ∈ A, x ∈ B → ∃ i, p i = x)
    (hl : inside A l) (hk : inside A k) (agreement : agree p l k)
    {t : List (Edge V)} (ht : inside B t) (hw : inside B w)
    (cl : clean (w ++ (t ++ l))) (ck : clean (w ++ (t ++ k))) :
    (live (edgeSet w) (edgeSet (t ++ l))).ncard =
    (live (edgeSet w) (edgeSet (t ++ k))).ncard := by
  rw [← simpleScore _ _ cl,← simpleScore _ _ ck]
  exact attach inj right inter hl hk agreement ht hw

end ForestWords.Four
