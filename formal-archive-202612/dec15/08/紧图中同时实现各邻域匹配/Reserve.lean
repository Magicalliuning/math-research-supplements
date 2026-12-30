import Std
namespace Reserve
universe u v

def mass {E : Type u} (xs : List E) (f : E → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: ys => f x + mass ys f

theorem plus {E : Type u} (xs : List E) (f g : E → Nat) :
    mass xs (fun x => f x + g x) = mass xs f + mass xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [mass, ih]; omega

theorem bound {E : Type u} (xs : List E) (f : E → Nat)
    (h : ∀ x ∈ xs, f x ≤ 2) : mass xs f ≤ 2 * xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun y hy => h y (by simp [hy]))
    simp only [mass, List.length_cons]
    omega

theorem transpose_mass {E : Type u} {D : Type v} (xs : List E) (ys : List D)
    (w : E → D → Nat) :
    mass xs (fun x => mass ys (w x)) =
      mass ys (fun y => mass xs (fun x => w x y)) := by
  induction xs with
  | nil =>
    change 0 = mass ys (fun _ => 0)
    induction ys with
    | nil => rfl
    | cons y ys ih => simp [mass, ← ih]
  | cons x xs ih =>
    simp only [mass, ih]
    exact (plus ys (w x) (fun y => mass xs (fun z => w z y))).symm

def light (f : E → Nat) (x : E) : Nat := if f x ≤ 1 then 1 else 0

theorem demand {E : Type u} (ys : List E) (f : E → Nat) :
    2 * ys.length ≤ mass ys f + 2 * mass ys (light f) := by
  induction ys with
  | nil => simp [mass]
  | cons y ys ih =>
    have a : 2 ≤ f y + 2 * light f y := by
      unfold light
      split <;> omega
    simp only [mass, List.length_cons]
    omega

/-- X and Y are the old and target differences. For distinct labels,
    take the lists without repetitions and w the conflict indicator. -/
theorem many {E : Type u} (xs ys : List E) (w : E → E → Nat)
    (cap : ∀ x ∈ xs, mass ys (w x) ≤ 2) :
    ys.length ≤ xs.length +
      mass ys (light (fun y => mass xs (fun x => w x y))) := by
  have a := bound xs (fun x => mass ys (w x)) cap
  rw [transpose_mass xs ys w] at a
  have b := demand ys (fun y => mass xs (fun x => w x y))
  omega

def DisjointRows {I : Type u} {E : Type v} (R : I → E → Prop) : Prop :=
  ∀ i j, i ≠ j → ∀ e, R i e → R j e → False

def put {I : Type u} {E : Type v} [DecidableEq I]
    (R : I → E → Prop) (j : I) (B : E → Prop) : I → E → Prop :=
  fun k => if k = j then B else R k

/-- Only one other row is changed, and its new labels avoid all other
    current rows. This is weaker than avoiding the whole old union. -/
theorem clear {I : Type u} {E : Type v} [DecidableEq I]
    (R : I → E → Prop) (i j : I) (e : E) (B : E → Prop)
    (ne : i ≠ j) (old : R j e) (sep : DisjointRows R)
    (free : ¬ B e) (safe : ∀ k, k ≠ j → ∀ x, B x → ¬ R k x) :
    DisjointRows (put R j B) ∧ put R j B i = R i ∧ ∀ k, ¬ put R j B k e := by
  refine ⟨?_, by simp [put, ne], ?_⟩
  · intro a b h x ha hb
    by_cases aj : a = j
    · subst a
      exact safe b (Ne.symm h) x (by simpa [put] using ha) (by simpa [put, Ne.symm h] using hb)
    by_cases bj : b = j
    · subst b
      exact safe a aj x (by simpa [put] using hb) (by simpa [put, aj] using ha)
    exact sep a b h x (by simpa [put, aj] using ha) (by simpa [put, bj] using hb)
  · intro k hk
    by_cases kj : k = j
    · exact free (by simpa [put, kj] using hk)
    exact sep k j kj e (by simpa [put, kj] using hk) old

/-- If all external holders can move off the requested label, a locally
    optimal row has no larger target. The hypothesis improve supplies
    the one-insertion test for the chosen objective. -/
theorem full {I : Type u} {E : Type v} [DecidableEq I]
    (R : I → E → Prop) (i : I) (xs ys : List E) (w : E → E → Nat)
    (cap : ∀ x ∈ xs, mass ys (w x) ≤ 2)
    (sep : DisjointRows R) (outside : ∀ y ∈ ys, ¬ R i y)
    (ok : (I → E → Prop) → Prop) (base : ok R)
    (replace : ∀ j, j ≠ i → ∀ y ∈ ys, R j y →
       ∃ B : E → Prop, ¬ B y ∧ (∀ k, k ≠ j → ∀ x, B x → ¬ R k x) ∧ ok (put R j B))
    (improve : ∀ S, ok S → DisjointRows S → S i = R i →
       ∀ y ∈ ys, (∀ k, ¬ S k y) → 2 ≤ mass xs (fun x => w x y)) :
    ys.length ≤ xs.length := by
  have high : ∀ y ∈ ys, 2 ≤ mass xs (fun x => w x y) := by
    intro y hy
    by_cases h : ∃ j, R j y
    · obtain ⟨j, hj⟩ := h
      have ji : j ≠ i := by
        intro eq
        subst j
        exact outside y hy hj
      obtain ⟨B, free, safe, valid⟩ := replace j ji y hy hj
      obtain ⟨ss, same, empty⟩ := clear R i j y B (Ne.symm ji) hj sep free safe
      exact improve _ valid ss same y hy empty
    exact improve R base sep rfl y hy (fun k hk => h ⟨k, hk⟩)
  have zero : ∀ l : List E, (∀ y ∈ l, 2 ≤ mass xs (fun x => w x y)) →
      mass l (light (fun y => mass xs (fun x => w x y))) = 0 := by
    intro l
    induction l with
    | nil => intro; rfl
    | cons y l ih =>
      intro hl
      have a := hl y (by simp)
      have b := ih (fun z hz => hl z (by simp [hz]))
      simp only [mass, b, light, if_neg (show ¬ mass xs (fun x => w x y) ≤ 1 by omega)]
  have fin := many xs ys w cap
  rw [zero ys high] at fin
  omega

end Reserve
#print axioms Reserve.transpose_mass
#print axioms Reserve.many
#print axioms Reserve.clear
#print axioms Reserve.full
