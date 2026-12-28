import Std
set_option autoImplicit false
namespace Local

variable {α β : Type}

/-- Count option-resource incidences. Duplicate resources may only raise cost. -/
def bill (xs : List α) (rs : List β) (hit : α → β → Bool) : Nat :=
  (rs.map (fun r => (xs.filter (fun x => hit x r)).length)).sum

theorem bill_cons (x : α) (xs : List α) (rs : List β) (hit : α → β → Bool) :
    bill (x::xs) rs hit = bill xs rs hit + (rs.filter (hit x)).length := by
  induction rs with
  | nil => simp [bill]
  | cons y ys ih =>
    unfold bill at *
    simp only [List.map_cons, List.sum_cons, ih]
    cases h : hit x y <;> simp [h] <;> omega

theorem pigeon (xs : List α) (rs : List β) (hit : α → β → Bool)
    (blocked : ∀ x ∈ xs, ∃ r ∈ rs, hit x r = true) :
    xs.length ≤ bill xs rs hit := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x tail ih =>
    obtain ⟨r,hr,hx⟩ := blocked x (List.mem_cons_self ..)
    have mem : r ∈ rs.filter (hit x) := List.mem_filter.mpr ⟨hr,hx⟩
    have pos : 0 < (rs.filter (hit x)).length :=
      List.length_pos_of_mem mem
    have rest := ih (fun a ha => blocked a (List.mem_cons_of_mem x ha))
    rw [bill_cons, List.length_cons]
    omega

theorem bill_bound (xs : List α) (rs : List β) (hit : α → β → Bool) (t : Nat)
    (bound : ∀ r ∈ rs, (xs.filter (fun x => hit x r)).length ≤ t) :
    bill xs rs hit ≤ rs.length * t := by
  induction rs with
  | nil => simp [bill]
  | cons r tail ih =>
    have start := bound r (List.mem_cons_self ..)
    have rest := ih (fun z hz => bound z (List.mem_cons_of_mem r hz))
    unfold bill at *
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- A fresh option against the precise earlier choices, not independent
    existence of options for separate tests. -/
theorem available (xs : List α) (old free : List β) (hit : α → β → Bool)
    (degree : 23 ≤ xs.length) (nold : old.length ≤ 6) (nfree : free.length ≤ 8)
    (once : ∀ r ∈ old, (xs.filter (fun x => hit x r)).length ≤ 1)
    (twice : ∀ r ∈ free, (xs.filter (fun x => hit x r)).length ≤ 2) :
    ∃ x ∈ xs, ∀ r ∈ old ++ free, hit x r = false := by
  apply Classical.byContradiction
  intro h
  have blocked : ∀ x ∈ xs, ∃ r ∈ old ++ free, hit x r = true := by
    intro x hx
    apply Classical.byContradiction
    intro no
    apply h
    refine ⟨x,hx,?_⟩
    intro r hr
    cases h' : hit x r with
    | false => rfl
    | true => exact False.elim (no ⟨r,hr,h'⟩)
  have all := pigeon xs (old ++ free) hit blocked
  have l := bill_bound xs old hit 1 once
  have r := bill_bound xs free hit 2 twice
  unfold bill at *
  rw [List.map_append, List.sum_append] at all
  omega

theorem bounds (r j : Nat) (hj : j ≤ r) (hr : r ≤ 3) :
    (r-1)+2*(j-1) ≤ 6 ∧
    (3-r)+(r-1)+3*(j-1) ≤ 8 ∧ 3*r ≤ 9 := by omega

/-- A forbidden external edge can hit the variable endpoints
    of at most two pairwise disjoint base pairs. -/
theorem atMostTwo {V : Type} (a b : V) (p q r : V → Prop)
    (pq : ∀ x, p x → ¬ q x) (pr : ∀ x, p x → ¬ r x)
    (qr : ∀ x, q x → ¬ r x) (hp : p a ∨ p b) (hq : q a ∨ q b) :
    ¬ (r a ∨ r b) := by
  intro hr
  rcases hp with h|h <;> rcases hq with k|k <;> rcases hr with l|l <;>
    first | exact pq _ h k | exact pr _ h l | exact qr _ k l

theorem count (n d m g a S : Nat)
    (split : 3*d ≤ 2*a)
    (small : n+d ≤ m+45*a)
    (large : 24*g ≤ n+d)
    (one : a ≤ S+d)
    (two : 2*m ≤ S+n+g) :
    23*n ≤ 6410*S ∧ n ≤ 279*S := by omega

theorem coverage (n q S c : Nat)
    (save : n ≤ 279*S) (bound : c+S ≤ 3*q+2*n) :
    c+(n+278)/279 ≤ 3*q+2*n := by omega

theorem sufficient (n q c : Nat)
    (bound : c+(n+278)/279 ≤ 3*q+2*n)
    (threshold : q ≤ (n+278)/279) :
    c ≤ 2*(q+n) := by omega

#print axioms bill_cons
#print axioms pigeon
#print axioms bill_bound
#print axioms available
#print axioms bounds
#print axioms atMostTwo
#print axioms count
#print axioms coverage
#print axioms sufficient
end Local
