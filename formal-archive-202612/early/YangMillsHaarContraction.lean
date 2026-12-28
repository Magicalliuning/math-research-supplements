import Mathlib.Tactic

/-! Coordinate check of the spin-zero contraction at one common link.
For a Haar unit quaternion u, its real coordinates obey E[u_i u_j]=δ_ij/4.
The scaled 24-cell checks the local contractions and their squared norms. -/
namespace YangMillsHaarContraction
open scoped BigOperators
noncomputable section

theorem covariance_contract (G : Fin 4 → Fin 4 → ℝ)
    (cov : ∀ i j, G i j = if i=j then 1/4 else 0) (a b : Fin 4 → ℝ) :
    (∑ i, ∑ j, 4*a i*b j*G i j) = ∑ i, a i*b i := by
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [cov, mul_ite, mul_zero]
  simp
  ring
end

private abbrev Q := ℤ × ℤ × ℤ × ℤ
private def points : List Q := do
  let coords : List ℤ := [-2,-1,0,1,2]
  let a ← coords
  let b ← coords
  let c ← coords
  let d ← coords
  if a*a+b*b+c*c+d*d=4 then pure (a,b,c,d) else []
private def dot (x y : Q) : ℤ :=
  x.1*y.1+x.2.1*y.2.1+x.2.2.1*y.2.2.1+x.2.2.2*y.2.2.2
private def conjQ (x : Q) : Q := (x.1,-x.2.1,-x.2.2.1,-x.2.2.2)
private def trMul (x y : Q) : ℤ := dot (conjQ x) y / 2

/-- Returns cell size, checked pairs, total squared product and four times
the singlet and complement squared norms, all before division by 24^3. -/
def certificate : ℕ × ℕ × ℤ × ℤ × ℤ := Id.run do
  let q := points
  let mut checked := 0
  let mut total := 0
  let mut singlet := 0
  let mut rest := 0
  for x in q do
    for y in q do
      let t := trMul x y
      let mut localSum := 0
      for u in q do
        let f := trMul x u * trMul (conjQ u) y
        localSum := localSum + f
        total := total + f*f
        singlet := singlet + t*t
        rest := rest + (2*f-t)^2
      if 2*localSum = (q.length : ℤ)*t then checked := checked+1
  return (q.length,checked,total,singlet,rest)

end YangMillsHaarContraction
