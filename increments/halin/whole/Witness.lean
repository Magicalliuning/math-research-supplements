import Composition
/-! A small kernel-computable verifier for finite lists of boundary obligations. -/
namespace Halin.Whole
open Port

/-- In a 13-bit row, five low bits are the far mask, the next five
the near mask and the last three the colour. -/
def readRow (n : Nat) : Row :=
  ⟨⟨(n / 1024 % 8) % 5, by omega⟩,fun i => n.testBit (5+i.val),fun i => n.testBit i.val⟩

def readState (n : Nat) : Profile :=
  triple (readRow (n / 67108864)) (readRow (n / 8192)) (readRow n)

def digit (n : Nat) (a : C) : C := ⟨(n / (5^a.val)) % 5, by omega⟩
/-- Base five, least significant first. The low five digits encode the
map, the next five its proposed inverse. -/
def substitution (n : Nat) : Relab := ⟨digit n,digit (n / 3125)⟩

instance (e : Relab) : Decidable e.Valid := by unfold Relab.Valid; infer_instance

def Offered (t : Tree) (xs : List Nat) :=
  ∀ n ∈ xs, Offers (fan t) (readState n)

def atIndex : List Nat → Nat → Option Nat
  | [], _ => none
  | n :: _, 0 => some n
  | _ :: xs, k+1 => atIndex xs k

theorem atIndex_mem {xs : List Nat} {i n} (h : atIndex xs i = some n) : n ∈ xs := by
  induction xs generalizing i with
  | nil => cases h
  | cons x xs ih =>
    cases i with
    | zero =>
      change some x = some n at h
      exact List.mem_cons.mpr (.inl (Option.some.inj h).symm)
    | succ i => exact List.mem_cons.mpr (.inr (ih h))

/-- Two seven-bit indices into the child lists, then two ten-digit
base-five substitutions separated at the decimal place 10^7. -/
def line (a b : Bool) (xs ys : List Nat) (goal code : Nat) : Bool :=
  match atIndex xs ((code / 128) % 128), atIndex ys (code % 128) with
  | some x, some y =>
    let p := substitution (code / 16384 / 10000000)
    let q := substitution (code / 16384 % 10000000)
    decide p.Valid && decide q.Valid &&
    decide (Step a b (p.act (readState x)) (q.act (readState y)) (readState goal))
  | _, _ => false

def check (a b : Bool) (xs ys : List Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | g::gs, w::ws => line a b xs ys g w && check a b xs ys gs ws
  | _, _ => false

def Builds (a b : Bool) (xs ys gs : List Nat) :=
  ∀ x y : Tree, IsTip x = a → IsTip y = b →
    Offered x xs → Offered y ys → Offered (.node x y) gs

theorem line_ok {xs ys : List Nat} {g w : Nat} {x y : Tree}
    (s : Offered x xs) (t : Offered y ys)
    (h : line (IsTip x) (IsTip y) xs ys g w = true) :
    Offers (fan (Tree.node x y)) (readState g) := by
  unfold line at h
  split at h
  next i j hi hj =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact compose (relabel (s i (atIndex_mem hi)) h.1.1)
      (relabel (t j (atIndex_mem hj)) h.1.2) h.2
  next => contradiction

theorem check_ok {xs ys gs : List Nat} {a b} (ws : List Nat)
    (h : check a b xs ys gs ws = true) : Builds a b xs ys gs := by
  rintro x y rfl rfl u v
  induction gs generalizing ws with
  | nil => intro g hg; cases hg
  | cons z zs ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      simp only [check,Bool.and_eq_true] at h
      intro g hg
      rcases List.mem_cons.mp hg with rfl|d
      · exact line_ok u v h.1
      · exact ih ws h.2 _ d

theorem end_ok {xs : List Nat} {t : Tree} (ht : t ≠ .leaf) (s : Offered t xs)
    (h : (xs.any fun n => decide (CanClose (readState n))) = true) :
    Colourable (Graph t) 5 := by
  obtain ⟨n,d,k⟩ := List.any_eq_true.mp h
  exact close_ok ht (s n d) (of_decide_eq_true k)

theorem Row.ext {a b : Row} (h : a.mark = b.mark) (k : a.near = b.near) (l : a.far = b.far) : a = b := by
  cases a; cases b; simp_all

theorem start_ok : Offered .leaf [12894603360] := by
  intro n d
  obtain rfl := List.mem_singleton.mp d
  have e : readState 12894603360 = seed := by
    funext i
    cases i <;> apply Row.ext <;> first | rfl | (funext j; revert j; decide)
  rw [e]
  exact seed_ok

end Halin.Whole
#print axioms Halin.Whole.check_ok
