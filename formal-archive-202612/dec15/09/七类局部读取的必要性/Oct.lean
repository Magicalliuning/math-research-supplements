import Mathlib.Tactic

namespace Erdos564Oct
abbrev F := ZMod 2

theorem twice (x : F) : x + x = 0 := by
  rw [← two_mul, show (2 : F) = 0 by decide, zero_mul]

def oct (f : Bool → Bool → Bool → F) : F :=
  f false false false + f false false true + f false true false +
  f false true true + f true false false + f true false true +
  f true true false + f true true true

/-- The constant toggle on all corners cancels; a single extra toggle remains. -/
theorem check_oct (p q r : Bool → Bool → F) (a : Bool → Bool → Bool → F) :
    oct (fun i j k => p i j + q j k + r k i + a i j k) = oct a := by
  unfold oct
  have h := twice (p false false + p false true + p true false + p true true +
    q false false + q false true + q true false + q true true +
    r false false + r false true + r true false + r true true)
  linear_combination h

theorem no_constant (f : Bool → Bool → Bool → F) (h : oct f = 1)
    (b : F) (hc : ∀ i j k, f i j k = b) : False := by
  have h0 : oct f = 0 := by
    simp only [oct, hc]
    linear_combination 4 * twice b
  exact zero_ne_one (h0.symm.trans h)

/-- Each bit marks whether the corresponding vertex belongs to the target.
The three masks below are sums of functions of at most two axes. -/
def bit (x : Bool) : F := if x then 1 else 0
def mask (x y z : Bool) (size : ℕ) : F :=
  match size with
  | 0 => 1 + bit x + bit y + bit z +
         bit x * bit y + bit y * bit z + bit z * bit x
  | 1 => bit x + bit x * bit y + bit x * bit z
  | _ => bit x * bit y

theorem missing (x y z : Bool) :
    mask x y z 0 = bit ((x && y && z) || (!x && !y && !z)) ∧
    mask x y z 1 = bit ((x && y && z) || (x && !y && !z)) ∧
    mask x y z 2 = bit ((x && y && z) || (x && y && !z)) := by
  cases x <;> cases y <;> cases z <;> decide

theorem cancelling (a b c i j k : F) :
    (a+i+j)+(b+j+k)+(c+k+i) = a+b+c := by
  linear_combination twice i + twice j + twice k

/-- The nine deviations are the six edges from a new point to old
points and the three edges between new points, on different axes. -/
structure Bits where
  a : F
  a' : F
  b : F
  b' : F
  c : F
  c' : F
  d : F
  e : F
  f : F


def good (v : Bits) : Prop :=
  v.a + v.a' = 0 ∧ v.b + v.b' = 0 ∧ v.c + v.c' = 0 ∧
  v.d + v.a' + v.b' = 0 ∧ v.e + v.a + v.c' = 0 ∧
  v.f + v.b + v.c = 0 ∧ v.d + v.e + v.f = 0

def build (x y z : F) : Bits := ⟨x,x,y,y,z,z,x+y,x+z,y+z⟩

theorem valid (x y z : F) : good (build x y z) := by
  simp only [good, build]
  refine ⟨twice x, twice y, twice z, ?_, ?_, ?_, ?_⟩
  · linear_combination twice x + twice y
  · linear_combination twice x + twice z
  · linear_combination twice y + twice z
  · linear_combination twice x + twice y + twice z

theorem recover (v : Bits) (h : good v) : build v.a v.b v.c = v := by
  rcases v with ⟨a,A,b,B,c,C,d,e,f⟩
  simp only [good] at h
  obtain ⟨ha,hb,hc,hd,he,hf,_⟩ := h
  have eq : ∀ x y : F, x + y = 0 → y = x := by
    intro x y hxy
    linear_combination hxy - twice x
  have hA := eq _ _ ha
  have hB := eq _ _ hb
  have hC := eq _ _ hc
  subst A B C
  have D : a+b=d := by linear_combination hd - twice d
  have E : a+c=e := by linear_combination he - twice e
  have G : b+c=f := by linear_combination hf - twice f
  simp only [build, D, E, G]

def witnesses : (F × F × F) ≃ {v : Bits // good v} where
  toFun x := ⟨build x.1 x.2.1 x.2.2, valid _ _ _⟩
  invFun v := (v.val.a,v.val.b,v.val.c)
  left_inv _ := rfl
  right_inv v := Subtype.ext (recover _ v.property)

theorem eight_of_512 :
    Nat.card {v : Bits // good v} = 8 ∧ Nat.card Bits = 512 := by
  have e : Bits ≃ (F × F × F × F × F × F × F × F × F) :=
    ⟨fun v => (v.a,v.a',v.b,v.b',v.c,v.c',v.d,v.e,v.f),
      fun (a,A,b,B,c,C,d,e,f) => ⟨a,A,b,B,c,C,d,e,f⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [← Nat.card_congr witnesses, Nat.card_congr e]
  simp [Nat.card_eq_fintype_card, F, ZMod.card]

theorem capacity (w k : ℕ) (hw : 1 ≤ w) (hk : 14*w < k) :
    7*w+7*(w-1)<k ∧ 6*w+1<k := by omega

#print axioms check_oct
#print axioms no_constant
#print axioms missing
#print axioms cancelling
#print axioms valid
#print axioms recover
#print axioms eight_of_512
#print axioms capacity
end Erdos564Oct
