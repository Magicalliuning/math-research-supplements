import WordTrace

/-!
# A finite system of forced forest probes on four terminals

Liuning Peng, developed with OpenAI Codex (GPT-6).
The four-point linear dependence is the four-terminal instance of
forest compatibility matrix compression.
-/

namespace ForestWords.Four
abbrev Port := Fin 4
abbrev Probe := List (Edge Port)

/-- Empty, six single edges, four triples, two double pairs, the spanning
tree and the remaining double pair. The first fourteen suffice. -/
def rep (i : Fin 15) : Probe :=
  ![[], [(0,1)], [(0,2)], [(0,3)], [(1,2)], [(1,3)], [(2,3)],
    [(0,1),(0,2)], [(0,1),(0,3)], [(0,2),(0,3)], [(1,2),(1,3)],
    [(0,1),(2,3)], [(0,2),(1,3)], [(0,1),(0,2),(0,3)], [(0,3),(1,2)]] i

def colors (i : Fin 15) : Port → ℕ :=
  ![![0,1,2,3],![1,1,2,3],![2,1,2,3],![3,1,2,3],![0,2,2,3],![0,3,2,3],![0,1,3,3],
    ![2,2,2,3],![3,3,2,3],![3,1,3,3],![0,3,3,3],
    ![1,1,3,3],![2,3,2,3],![3,3,3,3],![3,2,2,3]] i

def eval (c : Port → ℕ) : Probe → Option (Port → ℕ)
 | [] => some c
 | e::w => if c e.1 = c e.2 then none else eval (recolor c e) w

theorem evalRun (c : Port → ℕ) (w : Probe) :
    run (ker c) w = (eval c w).map ker := by
  induction w generalizing c with
  | nil => rfl
  | cons e w ih =>
    rw [run,eval,←mergeKer,ih]
    by_cases h : c e.1 = c e.2 <;> simp only [ker,h,if_true,if_false]; rfl

lemma evalEq (c : Port → ℕ) (w : Probe) (f : Port → ℕ)
    (h : ∀ x, (eval c w).map (fun t => t x) = some (f x)) :
    eval c w = some f := by
  cases k : eval c w with
  | none => have := h 0; simp [k] at this
  | some b =>
    congr 1
    funext x
    simpa [k] using h x

theorem runRep (i : Fin 15) : run Eq (rep i) = some (ker (colors i)) := by
  have c : ∀ i : Fin 15, ∀ x : Port,
      (eval Fin.val (rep i)).map (fun t => t x) = some (colors i x) := by decide +kernel
  rw [← toEq,evalRun,evalEq _ _ _ (c i)]
  rfl

set_option maxHeartbeats 3000000 in
private theorem coverTest : ∀ a b c d : Port,
    ∃ i : Fin 15, ∀ x y : Port, ![a,b,c,d] x = ![a,b,c,d] y ↔
      colors i x = colors i y := by decide +kernel

theorem cover {R : Reln Port} (h : Equivalence R) :
    ∃ i : Fin 15, R = ker (colors i) := by
  let s : Setoid Port := ⟨R,h⟩
  let lab (i : Port) := (Quotient.mk s i).out
  have eq (i j : Port) : R i j ↔ lab i = lab j := by
    change s.r i j ↔ _
    constructor
    · intro r
      exact congrArg (fun q : Quotient s => q.out) (Quotient.sound r)
    · intro k
      apply Quotient.exact
      have a := congrArg (Quotient.mk s) k
      simpa only [lab,Quotient.out_eq] using a
  have all : ![lab 0,lab 1,lab 2,lab 3] = lab := by
    funext x
    fin_cases x <;> rfl
  obtain ⟨i,hi⟩ := coverTest (lab 0) (lab 1) (lab 2) (lab 3)
  rw [all] at hi
  exact ⟨i,by funext x y; exact propext ((eq x y).trans (hi x y))⟩

lemma pullEqv {V : Type} (p : Port → V) {R : Reln V} (h : Equivalence R) :
    Equivalence (pull p R) :=
  ⟨fun _ => h.refl _,fun t => h.symm t,fun s t => h.trans s t⟩

def balance (f : Fin 15 → ℕ) : Prop :=
  f 7 + f 8 + f 9 + f 10 = f 11 + f 12 + f 13 + f 14

instance (f : Fin 15 → ℕ) : Decidable (balance f) := by unfold balance; infer_instance

theorem forceBalance {R : Reln Port} (h : Equivalence R) :
    balance (fun i => force R (rep i)) := by
  obtain ⟨i,rfl⟩ := cover h
  have test : ∀ i : Fin 15, balance (fun j => check (colors i) (rep j)) := by decide +kernel
  simp_rw [check_eq] at test
  exact test i

variable {V : Type}
noncomputable def obs (p : Port → V) (l : List (Edge V)) (i : Fin 15) :=
  score Eq l ((rep i).map (send p))

theorem balanceAll (p : Port → V) (l : List (Edge V)) {R : Reln V}
    (h : Equivalence R) :
    balance (fun i => score R l ((rep i).map (send p))) := by
  induction l generalizing R with
  | nil =>
    simp only [score_nil,force_pull]
    exact forceBalance (pullEqv p h)
  | cons e l ih =>
    have a := ih h
    have b := ih (glue_equiv h e)
    unfold balance at *
    dsimp only at a b
    simp only [score_cons]
    split <;> omega

def agree (p : Port → V) (l k : List (Edge V)) :=
  ∀ i : Fin 14, obs p l i.castSucc = obs p k i.castSucc

theorem recover (p : Port → V) {l k : List (Edge V)} (a : agree p l k) (i : Fin 15) :
    obs p l i = obs p k i := by
  by_cases hi : i.val < 14
  · exact a ⟨i.val,hi⟩
  have last : i = 14 := by omega
  have u : balance (obs p l) := balanceAll p l eqEquiv
  have v : balance (obs p k) := balanceAll p k eqEquiv
  have eq (n : Fin 15) (h : n.val < 14) : obs p l n = obs p k n := a ⟨n.val,h⟩
  unfold balance at u v
  rw [eq 7 (by decide),eq 8 (by decide),eq 9 (by decide),eq 10 (by decide),
      eq 11 (by decide),eq 12 (by decide),eq 13 (by decide)] at u
  rw [last]
  omega

end ForestWords.Four
