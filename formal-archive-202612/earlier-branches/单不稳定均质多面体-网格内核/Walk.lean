import Lift
import Windows
/-! Coverage and dynamic induction on an arbitrary even angular mesh. -/
namespace Mesh
open Remainder
noncomputable section

/-- h = N/2, so that 4h cells cover a complete turn. -/
def top (h j : ℕ) := min (4*h) (j*h)
def width (h j : ℕ) := if j = 0 then 1 else top h j
def atA (j i : ℕ) (a : Bool) := if j = 0 then 0 else i+a.toNat

structure Place (h R j : ℕ) where
  a : ℝ
  nn : 0 ≤ a
  hi : a < top h j ∨ j = 0 ∧ a = 0
  c : Cell R

variable {h R j : ℕ}
def Place.i (s : Place h R j) := ⌊s.a⌋₊
def Place.t (s : Place h R j) := s.a - s.i
def Place.ang (s : Place h R j) (a : Bool) := atA j s.i a

theorem Place.lt (s : Place h R j) : s.i < width h j := by
  by_cases z : j = 0
  · have hh : s.a = 0 := by
      rcases s.hi with a|a
      · simp [top,z] at a
        exact le_antisymm a.le s.nn
      · exact a.2
    simp [width,z,Place.i,hh]
  · rw [width,if_neg z]
    exact (Nat.floor_lt s.nn).mpr (s.hi.resolve_right (fun e => z e.1))

theorem Place.unit (s : Place h R j) : s.t ∈ U := by
  exact ⟨sub_nonneg.mpr (Nat.floor_le s.nn), (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)).le⟩

theorem Place.near (s : Place h R j) (b : Bool) :
    (s.ang b:ℝ)-1 ≤ s.a ∧ s.a < (s.ang b:ℝ)+1 := by
  have x : (s.i:ℝ) ≤ s.a := Nat.floor_le s.nn
  have y : s.a < (s.i:ℝ)+1 := Nat.lt_floor_add_one _
  by_cases z : j=0
  · have t := s.hi
    simp [z,top] at t
    simp [Place.ang,atA,z]
    rcases t with t|t <;> constructor <;> linarith [s.nn,t]
  · cases b <;> simp [Place.ang,atA,z] <;> constructor <;> linarith

theorem Place.step (s : Place h R j) (t : Place h R (j+1))
    (lo : s.a ≤ t.a) (hi : t.a ≤ s.a+h) :
    s.i ≤ t.i ∧ t.i ≤ s.i+h := by
  refine ⟨Nat.floor_mono lo,?_⟩
  have x : (t.i:ℝ) ≤ t.a := Nat.floor_le t.nn
  have y : s.a < (s.i:ℝ)+1 := Nat.lt_floor_add_one _
  have u : (t.i:ℝ) < s.i+(h:ℝ)+1 := by linarith only [hi,x,y]
  have v : t.i < s.i+h+1 := by exact_mod_cast u
  omega

theorem Place.closure {k : ℕ} (s : Place h R j) (t : Place h R k)
    (lo : 2*(h:ℝ) < s.a+t.a) (hi : s.a+t.a < 4*h) (a b : Bool) :
    2*h ≤ s.ang a+t.ang b+1 ∧ s.ang a+t.ang b ≤ 4*h+1 := by
  have x := s.near a
  have y := t.near b
  have u : 2*(h:ℝ) < s.ang a+(t.ang b:ℝ)+2 := by linarith only [x.2,y.2,lo]
  have v : (s.ang a:ℝ)+t.ang b < 4*h+2 := by linarith only [x.1,y.1,hi]
  have u' : 2*h < s.ang a+t.ang b+2 := by exact_mod_cast u
  have v' : s.ang a+t.ang b < 4*h+2 := by exact_mod_cast v
  omega

theorem Place.cover (hr : 0 < R) (a ρ : ℝ) (nonneg : 0 ≤ a)
    (ha : a < top h j ∨ j=0 ∧ a=0) (hv : ρ ∈ U) :
    ∃ s : Place h R j, s.a=a ∧ s.c.val=ρ := by
  obtain ⟨c,eq⟩ := Cell.cover hr ρ hv
  exact ⟨⟨a,nonneg,ha,c⟩,rfl,eq⟩

/-- Only the three monotone flag moves are admissible. -/
inductive Move where
  | skip | take | keep
deriving DecidableEq

def Move.src : Move → Bool | .keep => true | _ => false
def Move.dst : Move → Bool | .skip => false | _ => true
def moves := [Move.skip, Move.take, Move.keep]

structure Params where
  beta : ℕ
  eta : ℕ
  cap : ℕ

def unit : ℤ := 4194304

structure Arm where
  ax : ℕ → ℕ → ℤ
  V : ℕ → Bool → ℕ → ℕ
  A : ℕ → ℕ → ℕ → ℤ
  E : ℕ → ℕ → ℕ → Edge

def Arm.X (d : Arm) (j a : ℕ) (f : Bool) := fun i => d.V j f (atA j a i)
def Arm.goal (d : Arm) (j b k : ℕ) (m : Move) (z c : Bool) :=
  digit (d.V (j+1) m.dst (b+z.toNat)) (k+c.toNat) -
    (if m = .take then d.A (j+1) (b+z.toNat) (k+c.toNat) else 0)
def Arm.corners (d : Arm) (j a b : ℕ) := fun (x y : Bool) =>
  d.E j (atA j a x) (b+y.toNat)

def Arm.dual (d : Arm) (R j a b k : ℕ) (m : Move) :=
  Interval.select R k (d.X j a m.src) (d.goal j b k m) (d.corners j a b)

/-- For the first layer repeat the root angle twice. Extra unused
root radius entries may be set to negative sentinels. -/
def Arm.audit (d : Arm) (h R n : ℕ) : Bool :=
  decide (0 ≤ digit (d.V 0 false 0) R) &&
  (List.range n).all fun j =>
    (List.range (width h j)).all fun a =>
      (List.range (width h (j+1))).all fun b =>
        if a ≤ b ∧ b ≤ a+h then
          (List.range R).all fun k => moves.all fun m =>
            if j=0 ∧ m = .keep then true else
            Interval.possible R k (d.X j a m.src)
              (d.goal j b k m) (d.corners j a b)
        else true

def Arm.credit (d : Arm) (s : Place h R j) (m : Bool) := budget s.t s.c (d.X j s.i m)
def Arm.bonus (d : Arm) (t : Place h R (j+1)) (m : Move) (b c : Bool) :=
    if m = .take then d.A (j+1) (t.i+b.toNat) (t.c.ix c) else 0

theorem Arm.lookup {d : Arm} {n : ℕ} (good : d.audit h R n = true)
    (s : Place h R j) (t : Place h R (j+1)) (m : Move)
    (dep : j < n) (valid : ¬(j=0 ∧ m = .keep))
    (lo : s.a ≤ t.a) (hi : t.a ≤ s.a+h) :
    box R t.c.i (d.dual R j s.i t.i t.c.i m) (d.X j s.i m.src)
      (d.goal j t.i t.c.i m) (d.corners j s.i t.i) = true := by
  simp only [audit,Bool.and_eq_true,List.all_eq_true] at good
  have z := good.2 j (List.mem_range.mpr dep) s.i (List.mem_range.mpr s.lt)
    t.i (List.mem_range.mpr t.lt)
  rw [if_pos (s.step t lo hi)] at z
  simp only [List.all_eq_true] at z
  have w := z t.c.i (List.mem_range.mpr t.c.lt) m (by cases m <;> simp [moves])
  rw [if_neg valid] at w
  exact Interval.recover w

theorem Arm.step {d : Arm} {n : ℕ} (good : d.audit h R n = true)
    (s : Place h R j) (t : Place h R (j+1)) (m : Move)
    (dep : j < n) (valid : ¬(j=0 ∧ m = .keep))
    (lo : s.a ≤ t.a) (hi : t.a ≤ s.a+h)
    (p : Pay) (q : Envelope s.t t.t p (d.corners j s.i t.i)
      (d.dual R j s.i t.i t.c.i m).fan)
    (sl : 0 ≤ p.slack s.c.val t.c.val) {reward : ℝ}
    (mark : reward ≤ both t.t t.c.w (fun b c => (d.bonus t m b c:ℝ))) :
    d.credit s m.src + (p.charge s.c.val t.c.val + reward) ≤ d.credit t m.dst := by
  exact marked s.unit t.unit s.c t.c (W := d.X (j+1) t.i m.dst) q
    (lookup good s t m dep valid lo hi) sl mark

def Arm.vx (d : Arm) (R j a i : ℕ) := ceilQ (d.ax j a*node R i) (sqR R)
def Arm.support (d : Arm) (h R n : ℕ) (p : Params) : Bool :=
  (List.range n).all fun j => (List.range (top h (j+1)+1)).all fun a =>
    decide (1000*d.ax (j+1) a ≤ (p.cap:ℤ)*unit) &&
    (List.range (R+1)).all fun i =>
      decide ((p.eta:ℤ)*(1000*d.vx R (j+1) a i - p.beta*unit) ≤ 1000000*d.A (j+1) a i)

def Params.gain (p : Params) (X : ℝ) := (p.eta:ℝ)/1000*unit*(X-p.beta/1000)
def Hit (d : Arm) (t : Place h R (j+1)) (X : ℝ) :=
  ∃ x : ℝ, (unit:ℝ)*X = x*t.c.val ∧
    Nonempty (Ticket 0 t.t x (fun _ b => d.ax (j+1) (t.i+b.toNat)))

theorem Arm.mark {d : Arm} {n : ℕ} {p : Params} (pass : d.support h R n p = true)
    (t : Place h R (j+1)) (depth : j < n) {X : ℝ} (take : Hit d t X) :
    X ≤ (p.cap:ℝ)/1000 ∧
    p.gain X ≤ both t.t t.c.w (fun b c => (d.bonus t .take b c:ℝ)) := by
  obtain ⟨x,eq,⟨q⟩⟩ := take
  have ep := q.eval (show (0:ℝ) ∈ U from ⟨le_rfl,zero_le_one⟩) t.unit
  have xup : (unit:ℝ)*X ≤ both t.t t.c.w
      (fun b c => (d.vx R (j+1) (t.i+b.toNat) (t.c.ix c):ℝ)) := by
    have hh := mul_le_mul_of_nonneg_right ep t.c.nn
    rw [eq]
    apply hh.trans
    have he : both 0 t.t (fun _ b => (d.ax (j+1) (t.i+b.toNat):ℝ)) * t.c.val =
        both t.t t.c.w (fun b c => (d.ax (j+1) (t.i+b.toNat):ℝ)*rad R (t.c.ix c)) := by
      unfold both Cell.val avg mix
      ring
    rw [he]
    apply mono t.unit
    intro b
    apply mono t.c.inside
    intro c
    exact atNode (Nat.zero_lt_of_lt t.c.lt) _ _
  simp only [support,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at pass
  have nodes (b : Bool) : t.i+b.toNat ∈ List.range (top h (j+1)+1) := by
    have u := t.lt
    simp [width] at u
    cases b <;> simp <;> omega
  constructor
  · have ax : avg t.t (fun b => (d.ax (j+1) (t.i+b.toNat):ℝ)) ≤
        (p.cap:ℝ)*unit/1000 := by
      apply common t.unit
      intro b
      have y := (Int.cast_le (R:=ℝ)).mpr (pass j (List.mem_range.mpr depth) _ (nodes b)).1
      push_cast at y
      linarith only [y]
    have h1 : x ≤ (p.cap:ℝ)*unit/1000 := by
      unfold both at ep
      rw [fixed] at ep
      exact ep.trans ax
    have hh : t.c.val ≤ 1 := common t.c.inside fun c =>
      (radius (Nat.zero_lt_of_lt t.c.lt) (t.c.ok c)).2
    have h2 := mul_le_mul_of_nonneg_right h1 t.c.nn
    unfold unit at *
    push_cast at *
    linarith only [h2,eq,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) p.cap)]
  · let f := fun (b c : Bool) => (d.vx R (j+1) (t.i+b.toNat) (t.c.ix c):ℝ)
    have e : both t.t t.c.w (fun b c =>
        (p.eta:ℝ)*(1000*f b c-p.beta*unit)/1000000) ≤
        both t.t t.c.w (fun b c => (d.bonus t .take b c:ℝ)) := by
      apply mono t.unit
      intro b
      apply mono t.c.inside
      intro c
      have y := (Int.cast_le (R:=ℝ)).mpr
        ((pass j (List.mem_range.mpr depth) _ (nodes b)).2 _
          (List.mem_range.mpr (Nat.lt_succ_of_le (t.c.ok c))))
      push_cast at y
      simp only [bonus,ite_true,f]
      linarith only [y]
    apply le_trans _ e
    have z := mul_le_mul_of_nonneg_left xup (Nat.cast_nonneg (α:=ℝ) p.eta)
    unfold Params.gain both avg mix at *
    dsimp only [f]
    linarith only [z]

/-- Dependent continuous path. These inputs are geometric slacks, charge
identities, smooth witnesses and one mark, never credit inequalities. -/
inductive Trail (h R : ℕ) (d : Arm) (p : Params) (X : ℝ) :
    {j : ℕ} → Place h R j → Bool → ℝ → Prop
  | root (s : Place h R 0) (w : s.c.w = 1) (last : s.c.ix true = R) :
      Trail h R d p X s false 0
  | add {j : ℕ} (s : Place h R j) (t : Place h R (j+1))
      (m : Move) {a : ℝ} (path : Trail h R d p X s m.src a)
      (lo : s.a ≤ t.a) (hi : t.a ≤ s.a+h)
      (v : Pay) (q : Envelope s.t t.t v (d.corners j s.i t.i)
        (d.dual R j s.i t.i t.c.i m).fan)
      (sl : 0 ≤ v.slack s.c.val t.c.val)
      (hit : m = .take → Hit d t X) :
      Trail h R d p X t m.dst
        (a+(v.charge s.c.val t.c.val + if m = .take then p.gain X else 0))

theorem empty {d : Arm} {p : Params} {X a : ℝ} {s : Place h R 0} {f : Bool}
    (w : Trail h R d p X s f a) : f = false := by cases w; rfl

theorem account {d : Arm} {p : Params} {X a : ℝ} {s : Place h R j} {f : Bool}
    (w : Trail h R d p X s f a) {n : ℕ}
    (pass : d.audit h R n = true) (pay : d.support h R n p = true) (len : j ≤ n) :
    a ≤ d.credit s f ∧ (f=true → X ≤ (p.cap:ℝ)/1000) := by
  induction w with
  | root s z e =>
    have v := of_decide_eq_true (Bool.and_eq_true_iff.mp pass).1
    have v' := (Int.cast_le (R:=ℝ)).mpr v
    simp [Arm.credit,budget,both,Arm.X,atA,avg,mix,z,e]
    push_cast at v'
    linarith only [v']
  | @add j s t m a path lo hi v q sl hit ih =>
    have dep : j < n := len
    obtain ⟨ub,cap⟩ := ih (by omega)
    have valid : ¬(j=0 ∧ m = .keep) := by
      rintro ⟨rfl,rfl⟩
      exact Bool.noConfusion (empty path)
    have reward : (if m = .take then p.gain X else 0) ≤
        both t.t t.c.w (fun b c => (d.bonus t m b c:ℝ)) := by
      by_cases z : m = .take
      · subst m
        exact (Arm.mark pay t dep (hit rfl)).2
      · simp [Arm.bonus,z,both]
    refine ⟨(add_le_add_left ub _).trans
      (Arm.step pass s t m dep valid lo hi v q sl reward),?_⟩
    intro z
    cases m with
    | skip => contradiction
    | take => exact (Arm.mark pay t dep (hit rfl)).1
    | keep => exact cap rfl

end
end Mesh
