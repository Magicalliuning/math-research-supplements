import Readout

/-!
# A kernel-checked collision of endpoint phase observations
Liuning Peng (Magicalliuning), assisted by OpenAI Codex (GPT-6).
An application to A402155 of the information-loss check used for SevenProbe.
These are the true states starting from OMA.init, with all arrows south.
-/

namespace RotorTape
open RotorDepartures RotorOdometer RotorStacks OMA.S_oeis_a402155

abbrev Pt := ℤ × ℤ
def s : Pt := (0,1)
def e : Pt := (1,1)

/-- A proposed path is supplied most recent position first.
An entry on the axis releases the next walker without firing. -/
def follow (u : Pt) (xs : List Pt) : Pt :=
  if u.2=0 then s else u + dir (xs.count u % 4)

def valid : List Pt → Pt → Bool
  | [], v => decide (v=s)
  | u::xs, v => decide (v=follow u xs) && valid xs u

def floors : List Pt → ℕ
  | [] => 0
  | u::xs => floors xs + if u.2 = 0 then 1 else 0

theorem checked {xs : List Pt} {v : Pt} (h : valid xs v=true) :
    (st xs.length).pos = v ∧ (∀ p, dep xs.length p = xs.count p) ∧
      visits xs.length = floors xs := by
  induction xs generalizing v with
  | nil =>
    have hv : v=s := of_decide_eq_true h
    subst v
    exact ⟨rfl,fun _ => rfl,rfl⟩
  | cons u xs ih =>
    rw [valid,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨pos,ct,k⟩ := ih h.2
    rw [List.length_cons]
    refine ⟨?_,?_,?_⟩
    · rw [next_eq,h.1]
      by_cases hy : u.2=0
      · simp [follow,step,pos,hy,s]
      · have ph := phase_eq xs.length u hy
        rw [ct] at ph
        simp [follow,step,pos,hy,ph]
    · intro p
      change Nat.count _ (xs.length+1) = _
      rw [Nat.count_succ]
      change dep xs.length p + (if (st xs.length).pos=p then 1 else 0) = _
      simp [ct,pos,List.count_cons]
    · change Nat.count _ (xs.length+1) = _
      rw [Nat.count_succ]
      change visits xs.length + (if (st xs.length).pos.2=0 then 1 else 0) = _
      rw [k,pos,floors]

theorem finished {xs : List Pt} {n : ℕ} (h : valid xs (0,0)=true)
    (hn : floors xs + 1 = n) : ∀ p, odometer n p = xs.count p := by
  obtain ⟨a,b,c⟩ := checked h
  have e : stopTime n = xs.length := by
    have hv : visits xs.length + 1 = n := c ▸ hn
    have g : (st xs.length).pos.2=0 := congrArg Prod.snd a
    rw [← hv,stopTime,if_neg (by omega),Nat.add_sub_cancel]
    exact Nat.nth_count (p:=fun t => (st t).pos.2=0) g
  intro p
  rw [odometer,e,b]

def tape13 : List Pt := [
  (0,1), (-1,0), (-1,1), (0,1), (4,0), (4,1), (3,1), (3,2), (2,2), (2,3),
  (1,3), (0,3), (0,2), (1,2), (1,3), (1,2), (0,2), (0,1), (1,0), (1,1),
  (0,1), (0,0), (0,1), (-2,0), (-2,1), (-1,1), (0,1), (0,2), (-1,2), (-1,1),
  (-1,2), (0,2), (0,3), (0,2), (0,1), (1,1), (0,1), (0,0), (0,1), (-1,1),
  (0,1), (3,0), (3,1), (2,1), (2,2), (1,2), (1,1), (1,2), (0,2), (0,1),
  (2,0), (2,1), (1,1), (0,1), (0,0), (0,1), (-1,0), (-1,1), (0,1), (0,2),
  (0,1), (1,0), (1,1), (0,1), (0,0), (0,1)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem values13 : odometer 13 s = 17 ∧ odometer 13 e = 5 := by
  have h := finished (xs:=tape13) (n:=13) (by decide +kernel) (by decide +kernel)
  rw [h,h]
  decide +kernel

def tape20 : List Pt := [
  (0,1), (-1,1), (0,1), (0,2), (0,1), (1,0), (1,1), (0,1), (0,0), (0,1),
  (-1,0), (-1,1), (0,1), (-3,0), (-3,1), (-3,2), (-2,2), (-1,2), (-1,3), (-2,3),
  (-2,2), (-2,3), (-1,3), (-1,4), (-1,3), (-1,2), (0,2), (1,2), (1,3), (0,3),
  (0,2), (0,3), (-1,3), (0,3), (0,4), (0,3), (1,3), (1,4), (1,3), (1,2),
  (2,2), (1,2), (0,2), (0,1), (1,1), (1,2), (1,1), (0,1), (0,0), (0,1),
  (0,2), (-1,2), (-2,2), (-2,1), (-1,1), (-1,2), (-1,1), (0,1), (-1,1), (-2,1),
  (-2,2), (-1,2), (-1,3), (-1,2), (0,2), (0,1), (5,0), (5,1), (4,1), (4,2),
  (3,2), (3,3), (2,3), (2,2), (2,1), (1,1), (0,1), (0,0), (0,1), (-1,0),
  (-1,1), (0,1), (4,0), (4,1), (3,1), (3,2), (2,2), (2,3), (1,3), (0,3),
  (0,2), (1,2), (1,3), (1,2), (0,2), (0,1), (1,0), (1,1), (0,1), (0,0),
  (0,1), (-2,0), (-2,1), (-1,1), (0,1), (0,2), (-1,2), (-1,1), (-1,2), (0,2),
  (0,3), (0,2), (0,1), (1,1), (0,1), (0,0), (0,1), (-1,1), (0,1), (3,0),
  (3,1), (2,1), (2,2), (1,2), (1,1), (1,2), (0,2), (0,1), (2,0), (2,1),
  (1,1), (0,1), (0,0), (0,1), (-1,0), (-1,1), (0,1), (0,2), (0,1), (1,0),
  (1,1), (0,1), (0,0), (0,1)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem values20 : odometer 20 s = 29 ∧ odometer 20 e = 9 := by
  have h := finished (xs:=tape20) (n:=20) (by decide +kernel) (by decide +kernel)
  rw [h,h]
  decide +kernel

def tape27 : List Pt := [
  (0,1), (-1,0), (-1,1), (0,1), (6,0), (6,1), (5,1), (5,2), (4,2), (4,3),
  (3,3), (3,4), (2,4), (2,3), (2,4), (1,4), (0,4), (0,3), (0,2), (0,1),
  (1,0), (1,1), (0,1), (0,0), (0,1), (-2,0), (-2,1), (-3,1), (-2,1), (-1,1),
  (-1,2), (-1,1), (0,1), (2,0), (2,1), (2,2), (1,2), (0,2), (0,1), (1,1),
  (1,2), (1,1), (2,1), (1,1), (0,1), (0,0), (0,1), (-1,1), (0,1), (0,2),
  (0,1), (1,0), (1,1), (0,1), (0,0), (0,1), (-1,0), (-1,1), (0,1), (-3,0),
  (-3,1), (-3,2), (-2,2), (-1,2), (-1,3), (-2,3), (-2,2), (-2,3), (-1,3), (-1,4),
  (-1,3), (-1,2), (0,2), (1,2), (1,3), (0,3), (0,2), (0,3), (-1,3), (0,3),
  (0,4), (0,3), (1,3), (1,4), (1,3), (1,2), (2,2), (1,2), (0,2), (0,1),
  (1,1), (1,2), (1,1), (0,1), (0,0), (0,1), (0,2), (-1,2), (-2,2), (-2,1),
  (-1,1), (-1,2), (-1,1), (0,1), (-1,1), (-2,1), (-2,2), (-1,2), (-1,3), (-1,2),
  (0,2), (0,1), (5,0), (5,1), (4,1), (4,2), (3,2), (3,3), (2,3), (2,2),
  (2,1), (1,1), (0,1), (0,0), (0,1), (-1,0), (-1,1), (0,1), (4,0), (4,1),
  (3,1), (3,2), (2,2), (2,3), (1,3), (0,3), (0,2), (1,2), (1,3), (1,2),
  (0,2), (0,1), (1,0), (1,1), (0,1), (0,0), (0,1), (-2,0), (-2,1), (-1,1),
  (0,1), (0,2), (-1,2), (-1,1), (-1,2), (0,2), (0,3), (0,2), (0,1), (1,1),
  (0,1), (0,0), (0,1), (-1,1), (0,1), (3,0), (3,1), (2,1), (2,2), (1,2),
  (1,1), (1,2), (0,2), (0,1), (2,0), (2,1), (1,1), (0,1), (0,0), (0,1),
  (-1,0), (-1,1), (0,1), (0,2), (0,1), (1,0), (1,1), (0,1), (0,0), (0,1)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem values27 : odometer 27 s = 37 ∧ odometer 27 e = 13 := by
  have h := finished (xs:=tape27) (n:=27) (by decide +kernel) (by decide +kernel)
  rw [h,h]
  decide +kernel

end RotorTape
#print axioms RotorTape.values27
