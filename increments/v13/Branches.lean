import RadiusTest
namespace V13.Tube
open Gram Orbit

abbrev Links := List (Labels × Labels)

def between (l : Links) (i j : Labels) : List Labels → Bool
  | [] => decide (i = j)
  | k::t => decide ((i,k) ∈ l) && between l k j t

theorem descent (d : Labels → ℕ) (l : Links) (valid : ∀ e ∈ l, d e.2 < d e.1)
    (i j : Labels) (t : List Labels) (h : between l i j t = true) : d j ≤ d i := by
  induction t generalizing i with
  | nil =>
    rw [between,decide_eq_true_eq] at h
    rw [h]
  | cons k t ih =>
    rw [between,Bool.and_eq_true,decide_eq_true_eq] at h
    exact (ih k h.2).trans (valid (i,k) h.1).le

inductive Node where
  | close : List Arc → Node
  | back : Labels → Labels → List Labels → Node
  | ask : Labels → (Labels → Node) → Node

def verify (P : Data) (r : Labels) (l : Links) : Node → Bool
  | .close s =>
    s.all (fun e => decide (e.1=e.2.1 ∨ (e.1,e.2.1) ∈ l)) && validMatrix (comboMat P r s)
  | .back i j t => decide ((i,j) ∈ l) && between l j i t
  | .ask i f => decide (i ≠ r) &&
      (List.finRange 13).all (fun j => verify P r ((i,j)::l) (f j))

theorem noBranch {v : Labels → E} {X : Fin 3 → E} {P : Data} {r : Labels}
    (a : approx v P X) (nz : ∃ i, X i ≠ 0) (h : Shape v)
    (T : Node) (l : Links) (check : verify P r l T = true)
    (p : Labels → Labels) (w : works v r p)
    (sel : ∀ e ∈ l, e.1 ≠ r ∧ p e.1 = e.2) : False := by
  induction T generalizing l with
  | close s =>
    rw [verify,Bool.and_eq_true,List.all_eq_true] at check
    refine closeList a nz r s ?_ check.2
    intro e he
    have q := of_decide_eq_true (check.1 e he)
    rw [validPair]
    split
    · exact rootTop h w _
    · rename_i ne
      obtain ⟨n,eq⟩ := sel _ (q.resolve_left ne)
      change p e.1 = e.2.1 at eq
      rw [← eq]
      exact (arrow_iff h _ _).mp (w _ n).2
  | back i j t =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨d,down⟩ := rankSteps h w
    have sub (e) (he : e ∈ l) : d e.2 < d e.1 := by
      obtain ⟨n,eq⟩ := sel e he
      rw [← eq];exact down _ n
    exact (sub (i,j) check.1).not_ge (descent d l sub j i t check.2)
  | ask i f ih =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at check
    apply ih (p i) _ (check.2 _ (List.mem_finRange (p i)))
    rw [List.forall_mem_cons]
    exact ⟨⟨check.1,rfl⟩,sel⟩

def rejectedRoot (P : Data) (r : Labels) :=
  ∀ (v : Labels → E) (X : Fin 3 → E), Shape v → (∃ i, X i ≠ 0) →
    fits v P X 3 → ¬monoAt (hull v) (v r)

theorem reject (r : Labels) (T : Node) (verified : verify sample r [] T = true) :
    rejectedRoot sample r := by
  intro v X h nz near m
  obtain ⟨p,w⟩ := works_of_mono h m
  have shortAll : ∀ i, short (sample i) 100000 := by decide +kernel
  exact noBranch ⟨near,shortAll⟩ nz h _ _ verified p w (by simp)

end V13.Tube
