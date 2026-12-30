import FourSlack

/-! Action of one additional labelled contact on the fourteen observations. -/
namespace ForestWords.Four
abbrev Contact := Fin 6
def point : Contact → Edge Port := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def route (i : Contact) (j : Idx) : ℕ :=
  ![![1, 15, 7, 8, 7, 8, 11, 15, 15, 13, 13, 15, 13, 15],
    ![2, 7, 15, 9, 7, 12, 9, 15, 13, 15, 13, 13, 15, 15],
    ![3, 8, 9, 15, 14, 8, 9, 13, 15, 15, 13, 13, 13, 15],
    ![4, 7, 7, 14, 15, 10, 10, 15, 13, 13, 15, 13, 13, 15],
    ![5, 8, 12, 8, 10, 15, 10, 13, 15, 13, 15, 13, 15, 15],
    ![6, 11, 9, 9, 10, 10, 15, 13, 13, 15, 15, 15, 13, 15]] i j

def useRow (x : Fin 15 → ℕ) (n : ℕ) := if h : n < 15 then x ⟨n,h⟩ else 0

set_option maxHeartbeats 4000000 in
lemma actionCheck : ∀ k : Fin 15, ∀ i : Contact, ∀ j : Idx,
    check (colors k) (point i :: trial j) =
    useRow (fun a => check (colors k) (rep a)) (route i j) := by decide +kernel

lemma actBase {R : Reln Port} (h : Equivalence R) (i : Contact) (j : Idx) :
    force R (point i :: trial j) =
      useRow (fun a => force R (rep a)) (route i j) := by
  obtain ⟨k,rfl⟩ := cover h
  have a := actionCheck k i j
  simp_rw [check_eq] at a
  exact a

def full (x : Vec) (i : Fin 15) : ℤ :=
  if h : i.val < 14 then x ⟨i.val,h⟩ else x 7+x 8+x 9+x 10-x 11-x 12-x 13

def push (i : Contact) (x : Vec) (j : Idx) : ℤ :=
  if h : route i j < 15 then full x ⟨route i j,h⟩ else 0

def add (i : Contact) (x : Vec) (j : Idx) := x j + push i x j

variable {V : Type}
theorem fullObs (p : Port → V) (l : List (Edge V)) (i : Fin 15) :
    full (signature p l) i = (obs p l i : ℤ) := by
  unfold full
  split
  · rfl
  next h =>
    have last : i = 14 := by omega
    rw [last]
    have k : balance (obs p l) := balanceAll p l eqEquiv
    unfold balance at k
    have u := congrArg (fun n : ℕ => (n : ℤ)) k
    push_cast at u
    change (obs p l 7 : ℤ) + obs p l 8 + obs p l 9 + obs p l 10 -
      obs p l 11 - obs p l 12 - obs p l 13 = _
    linarith only [u]

lemma actScore (p : Port → V) (l : List (Edge V)) (i : Contact) (j : Idx)
    {R : Reln V} (h : Equivalence R) :
    score R l ((point i :: trial j).map (send p)) =
    useRow (fun a => score R l ((rep a).map (send p))) (route i j) := by
  induction l generalizing R with
  | nil =>
    simp only [score_nil,force_pull]
    exact actBase (pullEqv p h) i j
  | cons e l ih =>
    rw [score_cons,ih h,ih (glue_equiv h e)]
    unfold useRow
    split
    · exact (score_cons _ _ _ _).symm
    · by_cases k : R e.1 e.2 <;> simp [k]

theorem addSignature (p : Port → V) (l : List (Edge V)) (i : Contact) :
    signature p (send p (point i)::l) = add i (signature p l) := by
  funext j
  have k := actScore p l i j eqEquiv
  rw [List.map_cons] at k
  change (score Eq (send p (point i)::l) ((trial j).map (send p)) : ℤ) = _
  rw [optional eqEquiv,k,Nat.cast_add]
  unfold add push useRow
  split
  · rw [fullObs]; rfl
  · rfl

end ForestWords.Four
