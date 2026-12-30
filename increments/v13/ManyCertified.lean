import AdjustMany
import Triangle

open V13.Partition
noncomputable section
namespace V13.Gram

variable {n : ℕ} {I J : Type} [Fintype I] [Fintype J]

structure ConeData (n : ℕ) where
  d : Row n
  t : ℤ
  H : Mat n

structure Extra (n : ℕ) where
  S : Finset (Fin n)
  q : Fin n
  z : Row n
  C : Mat n
  D : Mat n

def Extra.evaluate (X : Fin n → E) (e : Extra n) : Charge (Fin n) where
  tetra := e.S
  mark := e.q
  z := lin X e.z
  c := form X e.C
  d := form X e.D

def Extra.term (e : Extra n) (s : Finset (Fin n)) : Mat n :=
  if s=e.S then minus (cornerTest e.z e.q) e.D else fun _ _ => 0

theorem Extra.formTerm (X : Fin n → E) (e : Extra n) (s : Finset (Fin n)) :
    form X (e.term s) = Charge.bonus X (e.evaluate X) s := by
  unfold term Charge.bonus evaluate
  simp only
  split
  · rw [subForm,cornerEq]
  simp [form]

def Extra.cornerChecks (ts : List (Term n)) (r : Fin n) (e : Extra n) :=
  e.S.Nonempty ∧ ∀ i ∈ e.S,
    positiveGiven r ts (minus (scale (-1) (cornerTest e.z i)) e.C) ∧
      positiveGiven r ts (minus (cornerTest e.z i) e.D)

theorem Extra.sound {X : Fin n → E} {e : Extra n} {r : Fin n} {ts : List (Term n)}
    (nz : X r ≠ 0) (steps : ∀ t ∈ ts, signed X t) (ok : e.cornerChecks ts r) :
    Charge.good X (e.evaluate X) := by
  refine ⟨ok.1,fun i hi => ?_⟩
  have l := (ok.2 i hi).2 X nz steps
  have u := (ok.2 i hi).1 X nz steps
  rw [positive,subForm,cornerEq] at l
  rw [positive,subForm,scaleForm,cornerEq,Int.cast_neg,Int.cast_one] at u
  exact ⟨(sub_pos.mp l).le,show 2*inner ℝ (lin X e.z) (X i) ≤ - form X e.C by linarith⟩

def matrixSum (m : I → Mat n) : Mat n := fun i j => ∑ k, m k i j

theorem sumForm (X : Fin n → E) (m : I → Mat n) :
    form X (matrixSum m) = ∑ i, form X (m i) := by
  simp only [form,matrixSum,Int.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm (s:=Finset.univ (α:=I))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

def headForm (u : ConeData n) (e : I → Extra n) (s : Finset (Fin n)) :=
  plus (baseTest u.d u.t u.H s) (matrixSum fun i => (e i).term s)

def allForms (u : ConeData n) (v : J → ConeData n) (e : I → Extra n) :=
  plus (plus u.H (matrixSum fun j => (v j).H))
    (matrixSum fun i => plus (e i).C (e i).D)

theorem manyCertificates (r : Fin n) (apex : J → Fin n) (ts : List (Term n))
    (u : ConeData n) (v : J → ConeData n) (e : I → Extra n)
    (balance : u.t + ∑ j, (v j).t = 0)
    (global : positiveGiven r ts (allForms u v e))
    (corners : ∀ i, (e i).cornerChecks ts r)
    (head : ∀ s : Finset (Fin n), s.card=4 → r ∈ s → positiveGiven r ts (headForm u e s))
    (more : ∀ j, ∀ s : Finset (Fin n), s.card=4 → apex j ∈ s →
      positiveGiven r ts (baseTest (v j).d (v j).t (v j).H s)) : rejected r ts := by
  intro w h nz ok
  let X := centerLabel w
  have g := global X nz ok
  rw [positive,allForms,addForm,addForm,sumForm,sumForm] at g
  simp only [addForm] at g
  apply g.not_ge
  refine chargedFans h r apex (fun i => (e i).evaluate X)
    (lin X u.d) u.t (form X u.H) (fun j => lin X (v j).d)
    (fun j => ((v j).t:ℝ)) (fun j => form X (v j).H)
    (by exact_mod_cast balance) (fun i => Extra.sound nz ok (corners i)) ?_ ?_
  · intro s c m
    have a := head s c m X nz ok
    rw [positive,headForm,addForm,baseTest,subForm,coneForm,sumForm] at a
    simp only [Extra.formTerm] at a
    change form X u.H ≤ expr X _ _ _ + _
    linarith only [a]
  intro j s c m
  have a := more j s c m X nz ok
  rw [positive,baseTest,subForm,coneForm] at a
  exact (sub_pos.mp a).le

end V13.Gram
#check V13.Gram.manyCertificates
#print axioms V13.Gram.Extra.sound
#print axioms V13.Gram.manyCertificates
