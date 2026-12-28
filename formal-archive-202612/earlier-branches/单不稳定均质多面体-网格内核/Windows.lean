import Integer
/-! Eliminate the proposed multipliers entirely. Each closed integer
window is an exact certificate for existence of a common multiplier. -/
namespace Mesh.Interval

def cap : ℤ := 114688

structure Cut where
  u : ℤ
  v : ℤ

structure Window where
  a : ℤ
  b : ℤ

def Window.ok (w : Window) (m : ℤ) := w.a ≤ m ∧ m ≤ w.b

def all : Window := ⟨0,cap⟩
def none : Window := ⟨0,-1⟩
def meet (p q : Window) : Window := ⟨max p.a q.a,min p.b q.b⟩
def atom (t : Cut) : Window :=
  if t.u = 0 then (if t.v < 0 then none else all)
  else if 0 < t.u then
    (if t.v < 0 then none else ⟨0,t.v/t.u⟩)
  else if t.v < 0 then ⟨min (cap+1) (ceilQ (-t.v) (-t.u)),cap⟩ else all
def run : List Cut → Window
  | [] => all
  | t :: ts => meet (atom t) (run ts)

theorem meet_iff (p q : Window) (m : ℤ) :
    (meet p q).ok m ↔ p.ok m ∧ q.ok m := by
  simp only [meet,Window.ok,max_le_iff,le_min_iff]
  exact and_and_and_comm

theorem atom_iff (t : Cut) (m : ℤ) (lo : 0 ≤ m) (hi : m ≤ cap) :
    (atom t).ok m ↔ m*t.u ≤ t.v := by
  unfold atom
  by_cases z : t.u=0
  · rw [if_pos z,z,mul_zero]
    split <;> simp only [Window.ok,none,all] <;> omega
  rw [if_neg z]
  by_cases s : 0 < t.u
  · rw [if_pos s]
    split
    · have h := mul_nonneg lo s.le
      simp only [Window.ok,none]
      omega
    · simp only [Window.ok,lo,true_and,Int.le_ediv_iff_mul_le s]
  rw [if_neg s]
  split
  · have q : 0 < -t.u := by omega
    have w : ceilQ (-t.v) (-t.u) ≤ m ↔ m*t.u ≤ t.v := by
      unfold ceilQ
      rw [neg_le,Int.le_ediv_iff_mul_le q]
      simp
    simp only [Window.ok,hi,and_true,min_le_iff,w]
    omega
  · have h := mul_nonpos_of_nonneg_of_nonpos lo (le_of_not_gt s)
    simp only [all,Window.ok]
    omega

theorem run_iff (ts : List Cut) (m : ℤ) :
    (run ts).ok m ↔ 0 ≤ m ∧ m ≤ cap ∧ ∀ t ∈ ts, m*t.u ≤ t.v := by
  induction ts with
  | nil => simp [run,all,Window.ok]
  | cons t ts ih =>
    rw [run,meet_iff,ih]
    simp only [List.forall_mem_cons]
    constructor
    · rintro ⟨h,lo,hi,z⟩
      exact ⟨lo,hi,(atom_iff t m lo hi).mp h,z⟩
    · rintro ⟨lo,hi,h,z⟩
      exact ⟨(atom_iff t m lo hi).mpr h,lo,hi,z⟩

theorem reuse (xs ys : List Cut) (m : ℤ) :
    (meet (run xs) (run ys)).ok m ↔ (run (xs++ys)).ok m := by
  simp only [meet_iff,run_iff,List.forall_mem_append]
  tauto

def data (R j : ℕ) (fan : Bool) (V : Bool → ℕ) (T : Bool → Bool → ℤ)
    (E : Bool → Bool → Edge) :=
  [false,true].flatMap fun a => [false,true].flatMap fun b => [false,true].flatMap fun c =>
    let i := j+c.toNat
    let p := line (sqR R) (node R i) (delta R i) (E a b) fan
    (List.range (R+1)).map fun r =>
      Cut.mk (slip (sqR R) (node R r) p)
        ((T b c - digit (V a) r - charge (sqR R) (node R r) (delta R r) p)*scale*sqR R)

theorem choice (R j : ℕ) (fan : Bool) (V : Bool → ℕ) (T : Bool → Bool → ℤ)
    (E : Bool → Bool → Edge) (m : ℕ) :
    (run (data R j fan V T E)).ok m ↔
      (m:ℤ) ≤ cap ∧ box R j ⟨fan,m⟩ V T E = true := by
  rw [run_iff]
  simp only [data,List.forall_mem_flatMap,List.forall_mem_map,box,row,check,List.all_eq_true,
    decide_eq_true_eq,Int.natCast_nonneg,true_and]

theorem live (R j : ℕ) (fan : Bool) (V : Bool → ℕ) (T : Bool → Bool → ℤ)
    (E : Bool → Bool → Edge) :
    let w := run (data R j fan V T E)
    w.a ≤ w.b ↔ ∃ m : ℕ, (m:ℤ) ≤ cap ∧ box R j ⟨fan,m⟩ V T E = true := by
  intro w
  constructor
  · intro le
    have yes : w.ok w.a := ⟨le_rfl,le⟩
    have z := ((run_iff _ _).mp yes).1
    refine ⟨w.a.toNat,(choice R j fan V T E _).mp ?_⟩
    rw [Int.toNat_of_nonneg z]
    exact yes
  · rintro ⟨m,hm⟩
    have u := (choice R j fan V T E m).mpr hm
    exact u.1.trans u.2


def feasible (w : Window) := decide (w.a ≤ w.b)

def choose (p q : Window) : Dual :=
  if feasible p then ⟨false,p.a.toNat⟩ else ⟨true,q.a.toNat⟩

def win (R j : ℕ) (V : Bool → ℕ) (T : Bool → Bool → ℤ)
    (E : Bool → Bool → Edge) (f : Bool) := run (data R j f V T E)

def select (R j : ℕ) (V : Bool → ℕ) (T : Bool → Bool → ℤ)
    (E : Bool → Bool → Edge) :=
  choose (win R j V T E false) (win R j V T E true)

def possible (R j : ℕ) (V : Bool → ℕ) (T : Bool → Bool → ℤ)
    (E : Bool → Bool → Edge) : Bool :=
  feasible (win R j V T E false) || feasible (win R j V T E true)

theorem least {R j : ℕ} {V : Bool → ℕ} {T : Bool → Bool → ℤ}
    {E : Bool → Bool → Edge} {f : Bool} (hp : feasible (win R j V T E f) = true) :
    box R j ⟨f,(win R j V T E f).a.toNat⟩ V T E = true := by
  let w := win R j V T E f
  have y : w.ok w.a := ⟨le_rfl,of_decide_eq_true hp⟩
  have z : 0 ≤ w.a := ((run_iff _ _).mp y).1
  apply ((choice R j f V T E w.a.toNat).mp _).2
  rw [Int.toNat_of_nonneg z]
  exact y

theorem recover {R j : ℕ} {V : Bool → ℕ} {T : Bool → Bool → ℤ}
    {E : Bool → Bool → Edge} (hp : possible R j V T E = true) :
    box R j (select R j V T E) V T E = true := by
  unfold select choose
  split
  · exact least (by assumption)
  · exact least ((Bool.or_eq_true_iff.mp hp).resolve_left (by assumption))

end Mesh.Interval
