import WordSemantics
namespace ForestWords
variable {V : Type}

def ker (c : V → ℕ) : Reln V := fun x y => c x = c y
def recolor (c : V → ℕ) (e : Edge V) : V → ℕ :=
  fun z => if c z = c e.1 then c e.2 else c z

lemma mergeKer (c : V → ℕ) (e : Edge V) :
    ker (recolor c e) = glue (ker c) e := by
  funext x y
  apply propext
  unfold ker recolor glue
  split_ifs <;> grind

def check (c : V → ℕ) : List (Edge V) → ℕ
  | [] => 1
  | e :: w => if c e.1 = c e.2 then 0 else check (recolor c e) w

def compute (c : V → ℕ) (w : List (Edge V)) : List (Edge V) → ℕ
  | [] => check c w
  | e :: l => compute c w l + if c e.1 = c e.2 then 0 else compute (recolor c e) w l

lemma check_eq (c : V → ℕ) (w : List (Edge V)) :
    check c w = force (ker c) w := by
  induction w generalizing c with
  | nil => rfl
  | cons e w ih =>
    rw [check,force,ih,mergeKer]
    by_cases eq : c e.1 = c e.2 <;> simp only [ker,eq,if_true,if_false]

theorem compute_eq (c : V → ℕ) (l w : List (Edge V)) :
    compute c w l = score (ker c) l w := by
  induction l generalizing c with
  | nil => exact check_eq c w
  | cons e l ih =>
    rw [compute,score_cons,ih,ih,mergeKer]
    by_cases eq : c e.1 = c e.2 <;> simp only [ker,eq,if_true,if_false]

lemma toEq {n : ℕ} : ker (Fin.val : Fin n → ℕ) = Eq := by
  funext x y
  exact propext Fin.ext_iff.symm

theorem count_computed {n : ℕ} (l w : List (Edge (Fin n))) (cl : clean (w ++ l)) :
    (live (edgeSet w) (edgeSet l)).ncard = compute Fin.val w l := by
  rw [compute_eq,toEq,simpleScore _ _ cl]

end ForestWords
