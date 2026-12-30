import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

namespace AbelianProjection

variable {A : Type*} [AddCommGroup A]

theorem reflection (h a b : A) :
    (h+a+b)-b=h+a ∧ (h+a+b)-a=h+b := by constructor <;> abel

theorem reflection_unique (h r a b : A) (e : r-b=h+a) : r=h+a+b := by
  rw [← e]; abel

theorem balance (a b c d e f : A)
    (z : (b-a)+(d-c)+(f-e)=0) : b+d+f=a+c+e := by
  rw [← sub_eq_zero]
  convert z using 1
  abel

variable {I : Type*}
def Same3 (a c e b d f : I) : Prop :=
  (b=a ∧ d=c ∧ f=e) ∨ (b=a ∧ d=e ∧ f=c) ∨
  (b=c ∧ d=a ∧ f=e) ∨ (b=c ∧ d=e ∧ f=a) ∨
  (b=e ∧ d=a ∧ f=c) ∨ (b=e ∧ d=c ∧ f=a)

def B3 (v : I → A) : Prop :=
  ∀ a c e b d f, v b+v d+v f = v a+v c+v e → Same3 a c e b d f

theorem alignment {v : I → A} (hv : B3 v) {a b c d e f : I}
    (ab : a≠b) (cd : c≠d) (ef : e≠f)
    (z : (v b-v a)+(v d-v c)+(v f-v e)=0) :
    ((b=c ∧ d=e ∧ f=a) ∨ (b=e ∧ d=a ∧ f=c)) ∧
    ¬((b=c ∧ d=e ∧ f=a) ∧ (b=e ∧ d=a ∧ f=c)) := by
  have h := hv a c e b d f (balance _ _ _ _ _ _ z)
  unfold Same3 at h
  grind

theorem positive_vertices (g a b e : A) :
    ∃ h, g=h+a ∧ g+(b-a)=h+b ∧ g+(b-a)+(e-b)=h+e := by
  refine ⟨g-a, ?_, ?_, ?_⟩ <;> abel

theorem negative_vertices (g a b c : A) :
    ∃ r, g=r-b ∧ g+(b-a)=r-a ∧ g+(b-a)+(a-c)=r-c := by
  refine ⟨g+b, ?_, ?_, ?_⟩ <;> abel

theorem corner (h a b c : A) :
    (h+a+b)+(c-b)=h+a+c ∧ (h+a+b)+(c-a)=h+b+c := by
  constructor <;> abel

theorem determinant {K : Type*} [CommRing K] (a b c : K) :
    (c-b)*(c^2-a^2)-(c-a)*(c^2-b^2)=(c-b)*(c-a)*(a-b) := by
  ring

theorem minimal_gap {t k t' k' : ℕ} (bad : 2*k<t)
    (smaller : t'≤2*k') (mono : k'≤k) (ext : t≤1+t') :
    t=2*k+1 := by omega

theorem avoid_pair {t k t' k' : ℕ} (bad : 2*k<t)
    (smaller : t'≤2*k') (mono : k'≤k) (ext : t≤2+t') :
    k'=k := by omega

theorem corner_residue (x y m : ℕ) (hm : m<3) :
    (x+2*y)%3=m ∨ ((x+1)+2*y)%3=m ∨ (x+2*(y+1))%3=m := by omega

theorem omit_smallest (x y z : ℕ) (hx : x≤y) (hz : x≤z) :
    2*(x+y+z) ≤ 3*(y+z) := by omega

theorem strict_majority (p s : ℤ) (hp : 11≤p)
    (hs : 2*(p-1)^2≤3*s) : p^2 < 2*s := by
  nlinarith [sq_nonneg (p-11)]

theorem flip_sign (N k s t n : ℤ) (maj : N<2*s)
    (cover : t=N*(2*k+1)) (pack : N*k+s≤n) : t<2*n := by
  rw [cover]
  linarith

theorem moments (x y z w : ℤ) (ct : x+y+z+w=0)
    (fst : y+2*z+3*w=0) (snd : y+4*z+9*w=0)
    (upp : y+w≤3) (low : -3≤y+w) : x=0 ∧ y=0 ∧ z=0 ∧ w=0 := by omega

abbrev Tag := Bool × Bool
def plusT (a b : Tag) : Tag := (Bool.xor a.1 b.1, Bool.xor a.2 b.2)
def rotate (a : Tag) : Tag := (a.2,Bool.xor a.1 a.2)

theorem opposite_omissions :
    ∀ (a b h : Tag), a≠b →
     ((rotate h=a ∨ rotate h=b) ↔
       ¬(rotate (plusT h (plusT a b))=a ∨ rotate (plusT h (plusT a b))=b)) := by
  rintro ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ <;> decide

theorem no_wrap (p h i j : ℕ) (space : h+6≤p) (step : i+j≤5) :
    (h+i+j)%p=h+i+j := Nat.mod_eq_of_lt (by omega)

theorem odd_saturation (N x y z : ℕ) (odd : N%2=1)
    (xy : x+y=N) (yz : y+z=N) (xz : x+z=N) : False := by omega

theorem k4_bound (p s : ℤ) (low : p^2+(p-5)^2≤s) (high : s<2*p^2) :
    0 < 2*p^2-s ∧ 2*p^2-s ≤ 10*p-25 := by constructor <;> linarith

#print axioms reflection
#print axioms reflection_unique
#print axioms balance
#print axioms alignment
#print axioms positive_vertices
#print axioms negative_vertices
#print axioms corner
#print axioms determinant
#print axioms minimal_gap
#print axioms avoid_pair
#print axioms corner_residue
#print axioms omit_smallest
#print axioms strict_majority
#print axioms flip_sign
#print axioms moments
#print axioms opposite_omissions
#print axioms no_wrap
#print axioms odd_saturation
#print axioms k4_bound

end AbelianProjection
