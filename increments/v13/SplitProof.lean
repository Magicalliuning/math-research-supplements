import RadialSplit

noncomputable section
namespace V13.Gram
open V13.Partition

variable {n : ℕ}
def inBox (X : Fin (n+1) → E) (b : List (Slice n)) := ∀ s ∈ b, s.inside X

def axialTest (M : Mat (n+1)) (ts : List (Term (n+1))) (b : List (Slice n))
    (qs z : List ℕ) :=
  plus (scale 10000 (plus M (combine ts qs))) (combine (b.map Slice.test) z)

def pairPositive (ts : List (Term (n+1))) (b : List (Slice n)) (M N : Mat (n+1)) :=
  ∀ X : Fin (n+1) → E, X 0 ≠ 0 → (∀ t ∈ ts, signed X t) → inBox X b →
    0 < form (axial (X 0) ∘ X) M + form (transverse (X 0) ∘ X) N

theorem twoBlocks (ts : List (Term (n+1))) (b : List (Slice n))
    (M N : Mat (n+1)) (qs z : List ℕ)
    (sa : symm M) (sb : symm N)
    (yes : pivots (axialTest M ts b qs z) = true)
    (tail : pivots (trim (plus N (combine ts qs))) = true) :
    pairPositive ts b M N := by
  intro X nz ok box
  let A := axial (X 0) ∘ X
  let B := transverse (X 0) ∘ X
  have ar : A 0 ≠ 0 := by unfold A;rw [Function.comp_apply,onRoot _ nz];exact nz
  have br : B 0 = 0 := offRoot _ nz
  have symA : symm (axialTest M ts b qs z) :=
    ((sa.plus' (combineSymm ts qs)).scale' _).plus' (combineSymm _ _)
  have symB : symm (trim (plus N (combine ts qs))) :=
    fun i j => sb.plus' (combineSymm ts qs) i.succ j.succ
  have hp := pivotPositive _ symA yes A ⟨0,ar⟩
  have hn : 0 ≤ form B (plus N (combine ts qs)) := by
    rw [trimForm B br]
    exact pivotNN _ symB tail
  have charge := negative ok qs
  rw [splitForm (X 0) X nz] at charge
  have signedBox : ∀ t ∈ b.map Slice.test, signed A t := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    exact sliceTerm nz _ (box s hs)
  have bound := negative signedBox z
  rw [axialTest,addForm,scaleForm,addForm,Int.cast_ofNat] at hp
  rw [addForm] at hn
  change form A (combine ts qs) + form B (combine ts qs) ≤ 0 at charge
  change 0 < form A M + form B N
  linarith only [hp,hn,charge,bound]

end V13.Gram
#print axioms V13.Gram.splitForm
#print axioms V13.Gram.sliceTerm
#print axioms V13.Gram.twoBlocks
