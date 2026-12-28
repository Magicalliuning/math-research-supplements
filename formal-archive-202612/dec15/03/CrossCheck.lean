import Init
/- A local check of the competing directions on Claudio Mattioni's V14_integer.json
(https://doi.org/10.5281/zenodo.24286668, CC BY 4.0).
The centroid numerator and denominator are from the previously checked boundary sum.
This file isolates the new tilted comparisons. It does not recertify the whole hull. -/
namespace CrossCheck
abbrev Z3 := Int × Int × Int
def D : Int := 4 * 90438831
def center (v : Z3) : Z3 :=
  (D*v.1 + 948565765, D*v.2.1 - 351349436, D*v.2.2 - 24043586)
def dot (a b : Z3) : Int :=
  a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2
def R : Z3 := center (-4,1000,-1)
def A : Z3 := center (-477,638,-3)
def B : Z3 := center (474,636,2)
def L : Z3 := center (-432,-355,-11)
def J : Z3 := center (518,-295,-6)
def big (p v : Z3) : Prop :=
  let n := dot R R
  let c := dot R p
  let q := n * dot p p - c*c
  let u := n * dot p v - c * dot R v
  let k := 349*n + 1000 * dot R v
  0 < c ∧ dot p p ≤ c ∧ 590^2 * c^2 ≤ 1000^2 * q ∧
    u < 0 ∧ (k < 0 ∨ k^2 * q < 590^2 * u^2)
theorem twoSides : big A J ∧ big B L := by
  unfold big A J B L R center dot D
  decide
#print axioms twoSides
end CrossCheck
