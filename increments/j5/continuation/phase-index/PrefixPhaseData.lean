import PrefixesPoly

/-! Finite arithmetic for a single diagonal phase. The three entries
are 1, (3+4i)/5 and (5+12i)/13. All stored phase products have
denominator 65^4. The formal checks only use integer arithmetic. -/
namespace Qutrit.PrefixPhaseData
open Qutrit.BernsteinCore Qutrit.BernsteinPoly Qutrit.PrefixesPoly
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

abbrev Tag := Nat × Nat × Nat
abbrev Gaussian := Int × Int

def mul (z w : Gaussian) : Gaussian :=
  (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1)
def bar (z : Gaussian) : Gaussian := (z.1,-z.2)
def diag : Nat → Gaussian
  | 0 => (65,0)
  | 1 => (39,52)
  | _ => (25,60)
def character (i : Nat) : Gaussian := mul (diag (i/3)) (bar (diag (i%3)))
def phase (i j : Nat) : Gaussian := mul (character i) (bar (character j))
def denom : Int := 17850625
def freq : Nat → Int
  | 0 | 1 | 16 => 17850625
  | 2 | 3 => 17301375
  | 4 => -4998175
  | 5 | 6 => 10710375
  | 7 | 8 => 13896025
  | 9 | 10 => -9062625
  | 11 | 12 => 6865625
  | 13 => -12569375
  | 14 | 15 => 2598375
  | _ => 15687425

def sign (g : Nat) : Int := (prefixBasisGroup g).1
def parity (g : Nat) : Int := (prefixBasisGroup g).2.1
def tags (g : Nat) : List Tag := (prefixBasisGroup g).2.2
def rev (p : Tag) : Tag := (p.1,p.2.2,p.2.1)
def flip (p : Tag) : Tag := (p.1,flipIdx p.2.2,flipIdx p.2.1)
def mirrors (p q : Tag) : Bool := p == q || p == rev q || p == flip q || p == rev (flip q)

def occurs (a b : Int) (p : Tag) : Bool :=
  (listRange 18).any fun g =>
    sign g == a && parity g == b && (tags g).any fun q => mirrors p q

def legitimate (k i j : Nat) : Bool :=
  Nat.ble i j && ((k == 0 && Nat.ble 1 i) || (k == 1 && Nat.blt i 8))

def covered (k i j : Nat) : Bool :=
  let p := (k,i,j)
  occurs 1 1 p &&
    (p == flip p || p == rev (flip p) || occurs 1 (-1) p) &&
    (i == j || (phase i j).2 != 0 || occurs (-1) (-1) p)

def coversAll : Bool :=
  (listRange 2).all fun k => (listRange 9).all fun i => (listRange 9).all fun j =>
    if legitimate k i j then covered k i j else true

def groupOK (g : Nat) : Bool :=
  (sign g == 1 || sign g == -1) && (parity g == 1 || parity g == -1) &&
  decide ((freq g)^2 ≤ denom^2) &&
  (tags g).all fun p =>
    let i := p.2.1
    let j := p.2.2
    legitimate p.1 i j && Nat.blt j 9 &&
    (phase i j).1 == freq g &&
    (freq g != denom || (phase i j).2 == 0) &&
    (sign g == 1 || i != j)

def separate (i j : Nat) : Bool :=
  i == j || freq i != freq j || parity i * parity j != 1 ||
    (freq i == denom && freq j == denom && sign i * sign j != 1)

theorem groups : ((listRange 18).all groupOK) = true := Eq.refl _
theorem separation :
    ((listRange 18).all fun i => (listRange 18).all fun j => separate i j) = true := Eq.refl _
theorem coverage : coversAll = true := Eq.refl _

theorem range_mem {n i : Nat} (hi : i < n) : i ∈ listRange n :=
  List.mem_of_getElem? (getElem?_eq_of_eq_map n id (listRange n) (by simp) i hi)

theorem range_lt {n i : Nat} (h : i ∈ listRange n) : i < n := by
  have aux : ∀ m : Nat, ∀ l : List Nat, (∀ z ∈ l, z < n) →
      m ≤ n → ∀ z ∈ listRange.go m l, z < n := by
    intro m
    induction m with
    | zero => intro l hl _; exact hl
    | succ m ih =>
      intro l hl hle
      rw [listRange.go]
      apply ih _ _ (by omega)
      intro z hz
      rcases List.mem_cons.mp hz with rfl|ht
      · omega
      · exact hl _ ht
  exact aux n [] (by simp) (Nat.le_refl n) i h

theorem group_ok {g : Nat} (hg : g < 18) : groupOK g = true :=
  List.all_eq_true.mp groups _ (range_mem hg)

theorem distinguish {i j : Nat} (hi : i < 18) (hj : j < 18) (hne : i ≠ j) :
    freq i ≠ freq j ∨ parity i * parity j ≠ 1 ∨
      (freq i = denom ∧ freq j = denom ∧ sign i * sign j ≠ 1) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp separation _ (range_mem hi)) _ (range_mem hj)
  simp [separate,hne,or_assoc,and_assoc] at h
  exact h

theorem cover {k i j : Nat} (hk : k < 2) (hi : i < 9) (hj : j < 9)
    (hp : legitimate k i j = true) : covered k i j = true := by
  have h := coverage
  simp only [coversAll,List.all_eq_true] at h
  simpa only [hp,if_true] using h k (range_mem hk) i (range_mem hi) j (range_mem hj)

theorem occurrence {a b : Int} {p : Tag} (h : occurs a b p = true) :
    ∃ g < 18, sign g = a ∧ parity g = b ∧ ∃ q ∈ tags g,
      (p = q ∨ p = rev q ∨ p = flip q ∨ p = rev (flip q)) := by
  simp only [occurs,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,
    mirrors,Bool.or_eq_true] at h
  obtain ⟨g,hg,⟨h1,h2⟩,q,hq,hh⟩ := h
  exact ⟨g,range_lt hg,h1,h2,q,hq,by simpa only [or_assoc] using hh⟩

#print axioms groups
#print axioms separation
#print axioms coverage
#print axioms distinguish
#print axioms cover
#print axioms occurrence
end Qutrit.PrefixPhaseData
