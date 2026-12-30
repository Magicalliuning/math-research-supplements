import Std
set_option autoImplicit false
namespace Pages

-- 0,1,2 are the corners. Satellite i+3 and tip i+6 have index i.
-- An edge with endpoints a < b is coded by 10*a+b.
def tri (a b c : Nat) : List Nat := [10*a+b,10*a+c,10*b+c]
def core : List (List Nat) :=
  [tri 0 1 2, tri 1 2 3, tri 0 2 4, tri 0 1 5,
   tri 0 4 6, tri 0 5 6, tri 1 3 7, tri 1 5 7, tri 2 3 8, tri 2 4 8]
def upper := core ++ [tri 0 1 3, tri 0 2 3]
def buy := [13,15,6,28,2]
def pack := [tri 0 1 2, tri 0 4 6, tri 1 3 7, tri 2 4 8]

def touches (S T : List Nat) := S.any (fun e => T.contains e)
def pay (L : List (List Nat)) (S : List Nat) : Nat :=
  (L.filter (touches S)).length

theorem subadd (L : List (List Nat)) (x : Nat) (S : List Nat) :
    pay L (x::S) ≤ pay L [x] + pay L S := by
  induction L with
  | nil => simp [pay]
  | cons t rest ih =>
    unfold pay at ih ⊢
    have h : touches (x::S) t = (touches [x] t || touches S t) := by
      simp [touches]
    cases ha : touches [x] t <;> cases hb : touches S t <;>
      simp [h, ha, hb] <;> omega

theorem load (e : Nat) : pay core [e] ≤ 2 := by
  by_cases he : e ∈ core.flatten
  · have cert : core.flatten.all (fun x => decide (pay core [x] ≤ 2)) = true := by decide
    exact of_decide_eq_true ((List.all_eq_true.mp cert) e he)
  · have h : core.filter (touches [e]) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro t ht
      obtain ⟨hm,hx⟩ := List.mem_filter.mp ht
      apply he
      exact List.mem_flatten.mpr ⟨t,hm,by simpa [touches] using hx⟩
    simp [pay,h]

theorem capacity (S : List Nat) : pay core S ≤ 2*S.length := by
  induction S with
  | nil => decide
  | cons e s ih =>
    have a := subadd core e s
    have b := load e
    rw [List.length_cons]
    omega

theorem lower (S : List Nat) (hits : ∀ t ∈ core, touches S t = true) :
    5 ≤ S.length := by
  have h : core.filter (touches S) = core := List.filter_eq_self.mpr hits
  have hb := capacity S
  unfold pay at hb
  rw [h] at hb
  have n : core.length = 10 := by decide
  omega

theorem witnesses :
    buy.length = 5 ∧ upper.all (touches buy) = true ∧
    pack.length = 4 ∧ pack.flatten.Nodup ∧
    pack.all (fun t => core.contains t) = true := by decide

#print axioms subadd
#print axioms load
#print axioms capacity
#print axioms lower
#print axioms witnesses
end Pages
