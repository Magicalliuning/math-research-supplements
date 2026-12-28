import Kern
open Matrix Zeta2
open scoped ComplexOrder Kronecker
namespace Wave.Cube
noncomputable section

def sum3 {α : Type} [Add α] (f : I3 → α) := f 0 + f 1 + f 2
theorem sum3_eq {α : Type} [AddCommMonoid α] (f : I3 → α) : sum3 f = ∑ i, f i := by
  rw [Fin.sum_univ_three,sum3]
def sg : I3 → I3 → I3 → Slot := ![![![0, 1, 2], ![1, 3, 4], ![2, 4, 5]],
      ![![1, 3, 4], ![3, 6, 7], ![4, 7, 8]],
      ![![2, 4, 5], ![4, 7, 8], ![5, 8, 9]]]
def eps : I3 → I3 → I3 → ℤ := ![![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]],
      ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]],
      ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]]
def xc : I3 → I3 → Line := ![![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0]]]

def dg (i j k : I3) : Line := fun p => if p = sg i j k then 2 else 0
def dx (i j k : I3) : Line :=
  sum3 fun r => eps r i j • xc k r + eps r i k • xc j r
def dl (i j k : I3) := dg i j k + dx i j k
def part (i j : I3) : Kern := sum3 fun a => sum3 fun b => kL (dl i a b) (dl j a b)
def massK : Kern := sum3 fun r => sum3 fun a => sum3 fun b =>
  (12:ℤ) • kL (dg r a b) (dg r a b) + (4:ℤ) • kN (dx r a b) (dx r a b)
def alphaK (t : Line → Line → Kern) : Kern := sum3 fun a => sum3 fun b => t (xc a b) (xc a b)
def betaK (t : Line → Line → Kern) (i j : I3) : Kern := sum3 fun a => t (xc i a) (xc j a)
def deltaK (t : Line → Line → Kern) (i j : I3) : Kern := sum3 fun a => t (xc a j) (xc a i)
def anti (i j : I3) : Kern :=
  (if i=j then (24:ℤ) • alphaK kL + (12:ℤ) • alphaK kR else 0) -
  (24:ℤ) • betaK kN i j - (12:ℤ) • deltaK kN i j +
  (27:ℤ) • betaK kR i j - (27:ℤ) • deltaK kL i j
def goalK : Table := fun i j =>
  ((if i=j then massK else 0) - (8:ℤ) • part i j) + anti i j
theorem sg_pure : ∀ i j k, (sg i j k).val < 10 := by decide +kernel
theorem xc_mix : ∀ i j, MixLine (xc i j) := by
  unfold MixLine
  decide +kernel
end
end Wave.Cube
