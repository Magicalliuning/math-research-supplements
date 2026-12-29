import FourMatrix
namespace ForestWords.Four
variable {V : Type} {p : Port → V} {l t w : List (Edge V)} {A B : Set V}

noncomputable def vec (p : Port → V) (l w : List (Edge V)) : Vec :=
  fun j => score Eq l (w ++ (trial j).map (send p))

noncomputable def signature (p : Port → V) (l : List (Edge V)) := vec p l []

lemma row_obs (p : Port → V) (l : List (Edge V)) (i : Fin 15) :
    pair (row i) (signature p l) = 2 * (obs p l i : ℤ) := by
  by_cases hi : i.val < 14
  · let j : Idx := ⟨i.val,hi⟩
    exact pairBasis j (signature p l)
  have last : i = 14 := by omega
  rw [last,pairExtra]
  have k : balance (obs p l) := balanceAll p l eqEquiv
  unfold balance at k
  have u := congrArg (fun n : ℕ => (n : ℤ)) k
  push_cast at u
  change 2 * ((obs p l 7 : ℤ) + obs p l 8 + obs p l 9 + obs p l 10 -
    obs p l 11 - obs p l 12 - obs p l 13) = _
  linarith only [u]

lemma forcedRow {R : Reln V} (hr : run Eq w = some R)
    {i : Fin 15} (hi : pull p R = ker (colors i)) :
    vec p [] w = row i := by
  funext j
  unfold vec row
  rw [score_nil,success hr,force_pull,hi,check_eq]

lemma glueForced (inj : Function.Injective p) (right : ∀ i, p i ∈ B)
    (inter : ∀ x ∈ A, x ∈ B → ∃ i, p i = x)
    (hl : inside A l) (hw : inside B w) :
    pair (vec p [] w) (signature p l) = 2 * (score Eq l w : ℤ) := by
  cases hr : run Eq w with
  | none =>
    have z : vec p [] w = fun _ => 0 := by
      funext i
      unfold vec
      rw [score_nil,failure hr,Nat.cast_zero]
    have z' := contractFail eqEquiv hr l []
    rw [List.append_nil] at z'
    rw [z,pairZero,z',Nat.cast_zero,mul_zero]
  | some R =>
    obtain ⟨i,hi⟩ := cover (pullEqv p (runEqv eqEquiv hr))
    have k : run Eq (rep i) = some (pull p R) := by rw [hi,runRep]
    rw [forcedRow hr hi,row_obs,replace inj right inter hl hw hr k]
    rfl

/-- Exact composition with arbitrary mandatory edges on the right. -/
theorem countGlue (inj : Function.Injective p) (right : ∀ i, p i ∈ B)
    (inter : ∀ x ∈ A, x ∈ B → ∃ i, p i = x)
    (hl : inside A l) (ht : inside B t) (hw : inside B w) :
    pair (vec p t w) (signature p l) = 2 * (score Eq (t ++ l) w : ℤ) := by
  induction t generalizing w with
  | nil => exact glueForced inj right inter hl hw
  | cons e t ih =>
    have rest : inside B t := fun x hx => ht _ (List.mem_cons_of_mem _ hx)
    have more : inside B (e::w) := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|k
      · exact ht _ (by simp)
      · exact hw _ k
    have eq : vec p (e::t) w = fun i => vec p t w i + vec p t (e::w) i := by
      funext j
      unfold vec
      rw [optional eqEquiv,Nat.cast_add,List.cons_append]
    rw [List.cons_append, optional eqEquiv, Nat.cast_add,mul_add,eq,pairAdd,ih rest hw,ih rest more]

/-- All computations below use integers. The factor four clears the
two inverses, one for forcing the probe and one for gluing. -/
def shifted (x : Vec) (w : Probe) : Vec :=
  fun j => pair (fun i => compute Fin.val (w ++ trial j ++ trial i) []) x

def transfer (x y : Vec) (w : Probe) : ℤ := pair (shifted x w) y
def product (x y : Vec) : Vec := fun i => transfer x y (trial i)

lemma shiftedEq (inj : Function.Injective p) (t : List (Edge V)) (w : Probe) :
    shifted (signature p t) w = fun i => 2 * vec p t (w.map (send p)) i := by
  funext j
  let g := w ++ trial j
  have eq : (fun i : Idx => (compute Fin.val (g ++ trial i) [] : ℤ)) =
      vec p [] (g.map (send p)) := by
    funext i
    unfold vec
    rw [compute_eq,toEq,score_nil,score_nil,← List.map_append,force_pull,pullEq p inj]
  change pair (fun i => (compute Fin.val (g ++ trial i) [] : ℤ)) _ = _
  rw [eq,glueForced (A := Set.univ) (B := Set.range p) inj
    (fun i => ⟨i,rfl⟩) (fun _ _ h => h) (fun _ _ => ⟨trivial,trivial⟩)
    (sendInside (p := p) (B := Set.range p) (fun i => ⟨i,rfl⟩) g)]
  unfold g vec
  rw [List.map_append]

theorem transferEq (inj : Function.Injective p) (right : ∀ i, p i ∈ B)
    (inter : ∀ x ∈ A, x ∈ B → ∃ i, p i = x)
    (hl : inside A l) (ht : inside B t) (w : Probe) :
    transfer (signature p t) (signature p l) w =
      4 * (score Eq (t ++ l) (w.map (send p)) : ℤ) := by
  unfold transfer
  rw [shiftedEq inj]
  simp only [two_mul,pairAdd,countGlue inj right inter hl ht (sendInside right w)]
  ring

theorem productEq (inj : Function.Injective p) (right : ∀ i, p i ∈ B)
    (inter : ∀ x ∈ A, x ∈ B → ∃ i, p i = x)
    (hl : inside A l) (ht : inside B t) :
    product (signature p t) (signature p l) = fun i => 4 * signature p (t ++ l) i := by
  funext i
  exact transferEq inj right inter hl ht (trial i)

end ForestWords.Four
