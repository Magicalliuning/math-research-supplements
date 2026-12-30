import BoardCost

/- Put the three landmarks on an L of side eight. A,B,C are the end,
    bend and other end respectively. All differences below refer to
    the original score with each unordered pair counted once. -/
namespace AnchorFormula
open Finset DelacorteRadialBound PrimeExchange
abbrev I := Label 9
abbrev S := Cell 9
abbrev Layout := Board 9
abbrev A : S := (0,8)
abbrev B : S := (0,0)
abbrev C : S := (8,0)

def marks : Finset I := {59,71,79}
def rest : Finset I := univ \ marks
def weight (i j : I) : ℤ := Nat.gcd (i.val+1) (j.val+1)
def edge (q : Layout) (i j : I) := weight i j * dst (q i) (q j)

def markSum (q : Layout) (x i : I) := weight i x * dst B (q x)
def common (q : Layout) : ℤ :=
  (∑ x ∈ rest, ∑ y ∈ rest, edge q x y) +
    2 * (∑ x ∈ rest, ∑ i ∈ marks, markSum q x i) + 2*64*40

def column (q : Layout) (i : I) := ∑ x ∈ rest, weight i x * (4 - ((q x).2.val : ℤ))
def row (q : Layout) (i : I) := ∑ x ∈ rest, weight i x * (4 - ((q x).1.val : ℤ))
def bonus (q : Layout) (i j : I) := column q i + row q j + 4 * weight i j

def ordering (i j k : I) := i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ({i,j,k} : Finset I) = marks

theorem triple {i j k : I} (h : ordering i j k) (f : I → ℤ) :
    ∑ x ∈ marks, f x = f i + f j + f k := by
  obtain ⟨a,b,c,e⟩ := h
  rw [← e,sum_insert (by simp [a,b]),sum_pair c];ring

theorem peel (f : I → ℤ) :
    ∑ x, f x = (∑ x ∈ rest, f x) + ∑ x ∈ marks, f x :=
  (sum_sdiff (subset_univ marks)).symm

theorem sym (q : Layout) (i j : I) : edge q i j = edge q j i := by
  unfold edge weight dst
  rw [Nat.gcd_comm]; ring

theorem separated (q : Layout) :
    raw q = (∑ x ∈ rest, ∑ y ∈ rest, edge q x y) +
      2 * (∑ x ∈ rest, ∑ i ∈ marks, edge q i x) +
      ∑ i ∈ marks, ∑ j ∈ marks, edge q i j := by
  change (∑ i, ∑ j, edge q i j) = _
  rw [peel (fun i => ∑ j, edge q i j)]
  have sub (i : I) := peel (edge q i)
  have shift : (∑ i ∈ marks, ∑ j ∈ rest, edge q i j) =
      ∑ j ∈ rest, ∑ i ∈ marks, edge q i j := sum_comm
  have flip : (∑ i ∈ rest, ∑ j ∈ marks, edge q i j) =
      ∑ i ∈ rest, ∑ j ∈ marks, edge q j i :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => sym q i j
  simp only [sub,sum_add_distrib,shift,flip]
  ring

theorem inside {i j k : I} (h : ordering i j k) :
    weight i j + weight i k + weight j k = 40 := by
  have a : (∑ x ∈ marks, ∑ y ∈ marks, if x = y then 0 else weight x y) = 80 := by
    decide +kernel
  have w (l m : I) : weight l m = weight m l := by unfold weight; rw [Nat.gcd_comm]
  rw [triple h] at a
  simp only [triple h,if_true,if_neg h.1,if_neg h.1.symm,if_neg h.2.1,if_neg h.2.1.symm,
    if_neg h.2.2.1,if_neg h.2.2.1.symm] at a
  linarith [w i j,w i k,w j k]

theorem mark_penalty (q : Layout) {i j k : I} (h : ordering i j k)
    (u : q i=A) (v : q j=C) (w : q k=B) :
    (∑ x ∈ marks, ∑ y ∈ marks, edge q x y) = 2*64*(40 + weight i j) := by
  have xx (l : I) : edge q l l = 0 := by simp [edge,dst]
  have ss : edge q i j = weight i j * 128 := by
    unfold edge;rw [u,v,show dst A C = 128 from by decide]
  have st : edge q i k = weight i k * 64 := by
    unfold edge;rw [u,w,show dst A B = 64 from by decide]
  have su : edge q j k = weight j k * 64 := by
    unfold edge;rw [v,w,show dst C B = 64 from by decide]
  rw [triple h]
  simp only [triple h,xx]
  linarith [inside h,sym q i j,sym q i k,sym q j k]

theorem formula (q : Layout) {i j k : I} (h : ordering i j k)
    (u : q i=A) (v : q j=C) (w : q k=B) :
    2 * (siteScore q : ℤ) = common q + 32 * bonus q i j := by
  have cross (x : I) : (∑ a ∈ marks, edge q a x) =
      (∑ a ∈ marks, markSum q x a) +
      16 * (weight i x * (4 - ((q x).2.val:ℤ)) + weight j x * (4 - ((q x).1.val:ℤ))) := by
    rw [triple h,triple h]
    unfold edge markSum
    rw [u,v,w]
    simp only [dst]
    norm_num
    ring
  rw [twice,separated,mark_penalty q h u v w]
  unfold common bonus column row
  simp only [cross,sum_add_distrib,← mul_sum]
  ring

end AnchorFormula
#print axioms AnchorFormula.formula
