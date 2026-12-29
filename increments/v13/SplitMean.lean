import SplitProof
open V13.Partition
noncomputable section
namespace V13.Gram
variable {n : ℕ} {J : Type} [Fintype J] [Nonempty J]

structure BlockData (n : ℕ) where
  H : Mat n
  z : ℤ
  d : Row n

def BlockData.localForm (b : BlockData n) (s : Finset (Fin n)) : Mat n :=
  plus (scale 2 b.H) (cone ((2:ℤ) • b.d) b.z s)

theorem blockForm (b : BlockData n) (X : Fin n → E) (s : Finset (Fin n)) :
    form X (b.localForm s) = 2*form X b.H + expr X (lin X ((2:ℤ) • b.d)) b.z s := by
  rw [BlockData.localForm,addForm,scaleForm,Int.cast_ofNat,coneForm]

def projections (R : E) : Bool → E →ₗ[ℝ] E
  | false => axial R
  | true => transverse R

def splitRejected (ts : List (Term (n+1))) (b : List (Slice n)) :=
  ∀ v : Fin (n+1) → E, Body (hull v) → centerLabel v 0 ≠ 0 →
    (∀ t ∈ ts, signed (centerLabel v) t) → inBox (centerLabel v) b → False

theorem splitReject (ts : List (Term (n+1))) (b : List (Slice n))
    (r : J → Fin (n+1)) (u v : J → BlockData (n+1))
    (zu : ∑ j, (u j).z = 0) (zv : ∑ j, (v j).z = 0)
    (hu : ∀ X, ∑ j, form X (u j).H = 0)
    (hv : ∀ X, ∑ j, form X (v j).H = 0)
    (tests : ∀ j (s : Finset (Fin (n+1))), s.card = 4 → r j ∈ s →
      pairPositive ts b ((u j).localForm s) ((v j).localForm s)) :
    splitRejected ts b := by
  intro w h nz steps box
  let X := centerLabel w
  let P := projections (X 0)
  let Y := P false ∘ X
  let Z := P true ∘ X
  let dir := fun j (c : Bool) => if c then lin Z ((2:ℤ) • (v j).d) else lin Y ((2:ℤ) • (u j).d)
  let tau := fun j (c : Bool) => if c then ((v j).z:ℝ) else ((u j).z:ℝ)
  let cost := fun j => -(2*form Y (u j).H+2*form Z (v j).H)
  have sum (c) : ∑ j, tau j c = 0 := by
    cases c
    · change ∑ j, ((u j).z:ℝ) = 0;exact_mod_cast zu
    change ∑ j, ((v j).z:ℝ) = 0;exact_mod_cast zv
  have loc (j) (s : Finset (Fin (n+1))) (card : s.card = 4) (mem : r j ∈ s) :
      cost j < combined X P (dir j) (tau j) s := by
    have m := tests j s card mem X nz steps box
    change 0 < form Y ((u j).localForm s) + form Z ((v j).localForm s) at m
    rw [blockForm,blockForm] at m
    rw [combined,Fintype.sum_bool]
    change -(2*form Y (u j).H+2*form Z (v j).H) <
      expr Z (lin Z ((2:ℤ) • (v j).d)) (v j).z s + expr Y (lin Y ((2:ℤ) • (u j).d)) (u j).z s
    linarith only [m]
  have q := multiple h r P dir tau cost sum loc
  unfold cost at q
  rw [Finset.sum_neg_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.mul_sum,hu,hv] at q
  linarith

end V13.Gram
#check V13.Gram.splitReject
#print axioms V13.Gram.splitReject
