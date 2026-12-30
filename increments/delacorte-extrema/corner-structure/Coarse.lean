import BlockPairs

/- Residues of label positions give a score residue. The compressed
   positions are not required to form a bijection. -/
namespace DelacorteRadialBound.Coarse
open Finset PrimeExchange
variable {n : ℕ}

def point (m : ℤ) (s : Cell n) := (GridR1.X s % (2*m),GridR1.Y s % (2*m))
def total (z : Label n → ℤ × ℤ) : ℤ :=
  ∑ i, ∑ j, if i < j then GridR1.weight i j *
    (((z i).1 - (z j).1)^2 + ((z i).2 - (z j).2)^2) else 0

theorem square (m a b : ℤ) :
    (a - b)^2 ≡ (a % (2*m) - b % (2*m))^2 [ZMOD 4*m] := by
  let k := a/(2*m) - b/(2*m)
  have t : a % (2*m) - b % (2*m) = (a-b) - 2*m*k := by
    unfold k
    linear_combination (Int.emod_add_mul_ediv a (2*m)) - (Int.emod_add_mul_ediv b (2*m))
  rw [t]
  exact Int.modEq_iff_dvd.mpr ⟨m*k^2 - (a-b)*k,by ring⟩

theorem board (m : ℤ) (q : Board n) :
    (siteScore q:ℤ) ≡ total (fun i => point m (q i)) [ZMOD 4*m] := by
  rw [cast_score,Int.modEq_iff_dvd]
  unfold total GridR1.score
  rw [← sum_sub_distrib]
  apply dvd_sum
  intro i _
  rw [← sum_sub_distrib]
  apply dvd_sum
  intro j _
  by_cases e : i < j
  · rw [if_pos e,if_pos e,← mul_sub]
    apply dvd_mul_of_dvd_right
    exact (((square m (GridR1.X (q i)) (GridR1.X (q j))).add
      (square m (GridR1.Y (q i)) (GridR1.Y (q j)))).dvd)
  simp [e]

theorem same_cells (m : ℤ) (q r : Board n) (h : ∀ i, point m (q i) = point m (r i)) :
    (siteScore q:ℤ) ≡ (siteScore r:ℤ) [ZMOD 4*m] := by
  have a := board m q
  simp only [h] at a
  exact a.trans (board m r).symm

theorem tighten {m : ℤ} (pos : 0 < m) (q : Board n) (U : ℤ)
    (b : (siteScore q:ℤ) ≤ U) :
    (siteScore q:ℤ) ≤ U - (U - total (fun i => point m (q i))) % (4*m) := by
  have eq : (U-(siteScore q:ℤ))%(4*m) = (U-total (fun i => point m (q i)))%(4*m) :=
    (board m q).sub_left U
  rw [← eq]
  have p : 0 < 4*m := by omega
  have y := mul_nonneg p.le (Int.ediv_nonneg (sub_nonneg.mpr b) p.le)
  have z := Int.emod_add_mul_ediv (U-(siteScore q:ℤ)) (4*m)
  omega

def demo : Board 3 :=
  let f : Equiv.Perm (Fin 9) :=
    ⟨![0,5,6,4,8,7,3,2,1], ![0,8,7,6,3,1,2,5,4],
     by intro i;fin_cases i <;> rfl, by intro i;fin_cases i <;> rfl⟩
  f.trans (finProdFinEquiv (m:=3) (n:=3)).symm

def other : Board 3 := (Equiv.swap 0 7).trans demo

/-- A gap of four despite both the same parity pair and the same
    squared radius for every individual label. -/
theorem sharp :
    (∀ i, point 1 (demo i) = point 1 (other i) ∧ radius 3 (demo i) = radius 3 (other i)) ∧
      siteScore demo = 144 ∧ siteScore other = 148 := by decide +kernel

end DelacorteRadialBound.Coarse
#print axioms DelacorteRadialBound.Coarse.board
#print axioms DelacorteRadialBound.Coarse.same_cells
#print axioms DelacorteRadialBound.Coarse.tighten
#print axioms DelacorteRadialBound.Coarse.sharp
