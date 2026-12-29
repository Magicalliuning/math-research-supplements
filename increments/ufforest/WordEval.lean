import Mathlib

/-!
# Labelled forest programs
Liuning Peng, prepared with OpenAI Codex (GPT-6).
The state is connectivity, including the isolated vertices. A repeated
edge is a new labelled copy, so trying to force it twice fails.
-/

namespace ForestWords
open SimpleGraph
abbrev Reln (V : Type) := V → V → Prop
abbrev Edge (V : Type) := V × V
def glue {V : Type} (R : Reln V) (e : Edge V) : Reln V :=
  fun x y => R x y ∨ R x e.1 ∧ R e.2 y ∨ R x e.2 ∧ R e.1 y

variable {V : Type}
open scoped Classical in
noncomputable def force (R : Reln V) : List (Edge V) → ℕ
  | [] => 1
  | e :: w => if R e.1 e.2 then 0 else force (glue R e) w

open scoped Classical in
noncomputable def branch (R : Reln V) (test : Reln V → ℕ) : List (Edge V) → ℕ
  | [] => test R
  | e :: w => branch R test w + if R e.1 e.2 then 0 else branch (glue R e) test w

theorem branch_add (R : Reln V) (f g : Reln V → ℕ) (l : List (Edge V)) :
    branch R (fun t => f t + g t) l = branch R f l + branch R g l := by
  induction l generalizing R with
  | nil => rfl
  | cons e l ih =>
    simp only [branch,ih]
    split <;> omega

theorem branch_mul (R : Reln V) (c : ℕ) (f : Reln V → ℕ) (l : List (Edge V)) :
    branch R (fun t => c * f t) l = c * branch R f l := by
  induction l generalizing R with
  | nil => rfl
  | cons e l ih =>
    simp only [branch,ih]
    split <;> ring

/-- The two legal insertion orders are equivalent, even with loops or repeated labels. -/
theorem switch (R : Reln V) (h : Equivalence R) (e f : Edge V) :
    (¬ R e.1 e.2 ∧ ¬ glue R e f.1 f.2) ↔ (¬ R f.1 f.2 ∧ ¬ glue R f e.1 e.2) := by
  unfold glue
  constructor
  · rintro ⟨a,b⟩
    refine ⟨fun r => b (Or.inl r),?_⟩
    rintro (r | ⟨s,t⟩ | ⟨s,t⟩)
    · exact a r
    · exact b (Or.inr (Or.inl ⟨h.symm s,h.symm t⟩))
    · exact b (Or.inr (Or.inr ⟨t,s⟩))
  · rintro ⟨a,b⟩
    refine ⟨fun r => b (Or.inl r),?_⟩
    rintro (r | ⟨s,t⟩ | ⟨s,t⟩)
    · exact a r
    · exact b (Or.inr (Or.inl ⟨h.symm s,h.symm t⟩))
    · exact b (Or.inr (Or.inr ⟨t,s⟩))

lemma glue_equiv {R : Reln V} (h : Equivalence R) (e : Edge V) : Equivalence (glue R e) := by
  refine ⟨fun x => Or.inl (h.refl x), ?_, ?_⟩
  · intro x y k
    rcases k with r|⟨r,s⟩|⟨r,s⟩
    · exact Or.inl (h.symm r)
    · exact Or.inr (Or.inr ⟨h.symm s,h.symm r⟩)
    · exact Or.inr (Or.inl ⟨h.symm s,h.symm r⟩)
  · intro x y z a b
    rcases a with u|⟨u,v⟩|⟨u,v⟩ <;> rcases b with r|⟨r,s⟩|⟨r,s⟩
    · exact Or.inl (h.trans u r)
    · exact Or.inr (Or.inl ⟨h.trans u r,s⟩)
    · exact Or.inr (Or.inr ⟨h.trans u r,s⟩)
    · exact Or.inr (Or.inl ⟨u,h.trans v r⟩)
    · exact Or.inr (Or.inl ⟨u,s⟩)
    · exact Or.inl (h.trans u s)
    · exact Or.inr (Or.inr ⟨u,h.trans v r⟩)
    · exact Or.inl (h.trans u s)
    · exact Or.inr (Or.inr ⟨u,s⟩)

theorem glue_le {R S : Reln V} (s : Equivalence S) (k : ∀ x y, R x y → S x y)
    (e : Edge V) (p : S e.1 e.2) : ∀ x y, glue R e x y → S x y := by
  rintro x y (a|⟨a,b⟩|⟨a,b⟩)
  · exact k _ _ a
  · exact s.trans (k _ _ a) (s.trans p (k _ _ b))
  · exact s.trans (k _ _ a) (s.trans (s.symm p) (k _ _ b))

theorem joinComm {R : Reln V} (h : Equivalence R) (e f : Edge V) :
    glue (glue R e) f = glue (glue R f) e := by
  have le (u v : Edge V) : ∀ x y, glue (glue R u) v x y → glue (glue R v) u x y := by
    have k := glue_equiv (glue_equiv h v) u
    exact glue_le k (glue_le k (fun _ _ t => Or.inl (Or.inl t)) u
      (Or.inr (Or.inl ⟨Or.inl (h.refl _), Or.inl (h.refl _)⟩))) v
        (Or.inl (Or.inr (Or.inl ⟨h.refl _,h.refl _⟩)))
  funext x y
  exact propext ⟨le e f _ _,le f e _ _⟩

theorem force_swap {R : Reln V} (h : Equivalence R) (e f : Edge V) (l : List (Edge V)) :
    force R (e :: f :: l) = force R (f :: e :: l) := by
  have k := switch R h e f
  simp only [force,joinComm h e f]
  split_ifs <;> first | rfl | tauto

theorem force_perm {R : Reln V} (h : Equivalence R) {l w : List (Edge V)} (p : l.Perm w) :
    force R l = force R w := by
  induction p generalizing R with
  | nil => rfl
  | cons x p ih => simp only [force,ih (glue_equiv h x)]
  | swap x y l => exact force_swap h y x l
  | trans _ _ ih ik => exact (ih h).trans (ik h)

theorem branch_append (R : Reln V) (test : Reln V → ℕ) (l w : List (Edge V)) :
    branch R test (l ++ w) = branch R (fun S => branch S test w) l := by
  induction l generalizing R with
  | nil => rfl
  | cons e l ih => simp only [List.cons_append,branch,ih]

variable {I : Type}
def pull (p : I → V) (R : Reln V) : Reln I := fun i j => R (p i) (p j)
def send (p : I → V) (e : Edge I) : Edge V := (p e.1,p e.2)

theorem force_pull (R : Reln V) (p : I → V) (l : List (Edge I)) :
    force R (l.map (send p)) = force (pull p R) l := by
  induction l generalizing R with
  | nil => rfl
  | cons e l ih =>
    rw [List.map_cons,force,force,ih]
    rfl

end ForestWords
