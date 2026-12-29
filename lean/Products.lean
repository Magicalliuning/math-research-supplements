import Tile
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker
namespace Wave.Short
noncomputable section

set_option maxHeartbeats 3000000

private theorem idx3 (u : I3) : u = 0 ∨ u = 1 ∨ u = 2 := by
  fin_cases u <;> decide

theorem assemble4 (r : ℝ) :
    1+r • bad 4 = tile 0 1 (r/2) (r/2) (r/2) +
      tile 0 2 (1-r/2) ((1+r)/2) (r/2) + tile 1 2 (1-r/2) ((1+r)/2) (r/2) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [tile,cell,Matrix.add_apply,Matrix.sub_apply,bad,Matrix.smul_apply,
    Matrix.one_apply,Complex.real_smul,sym,of_apply,mask,keep,Matrix.single_apply]
  rcases idx3 i with rfl|rfl|rfl <;> rcases idx3 a with rfl|rfl|rfl <;>
    rcases idx3 j with rfl|rfl|rfl <;> rcases idx3 b with rfl|rfl|rfl <;>
    norm_num [indices] <;> ring

theorem assemble5 (r : ℝ) :
    1+r • bad 5 = tile 0 1 (r^2/4) 1 (r/2) +
      tile 0 2 (1-r^2/4) (1+r) (r/2) + cell 1 2 (1+r) + cell 2 1 (1+r) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [tile,cell,Matrix.add_apply,Matrix.sub_apply,bad,Matrix.smul_apply,
    Matrix.one_apply,Complex.real_smul,sym,of_apply,mask,keep,Matrix.single_apply]
  rcases idx3 i with rfl|rfl|rfl <;> rcases idx3 a with rfl|rfl|rfl <;>
    rcases idx3 j with rfl|rfl|rfl <;> rcases idx3 b with rfl|rfl|rfl <;>
    norm_num [indices] <;> ring

theorem assemble6 :
    1+(2:ℝ) • bad 6 = tile 0 1 1 1 1 + cell 0 2 3 + cell 2 0 3 +
      cell 1 2 3 + cell 2 1 3 + cell 2 2 3 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [tile,cell,Matrix.add_apply,Matrix.sub_apply,bad,Matrix.smul_apply,
    Matrix.one_apply,Complex.real_smul,sym,of_apply,mask,keep,Matrix.single_apply]
  rcases idx3 i with rfl|rfl|rfl <;> rcases idx3 a with rfl|rfl|rfl <;>
    rcases idx3 j with rfl|rfl|rfl <;> rcases idx3 b with rfl|rfl|rfl <;>
    norm_num [indices]

theorem twelve : Pieces 12 (1+t4 • bad 4) := by
  rw [assemble4]
  have h : 0 < t4/2 := by linarith [t4_pos]
  have u : 0 < 1-t4/2 := by linarith [t4_bracket.2]
  have v : (1-t4/2)*((1+t4)/2)=(t4/2)^2 := by linear_combination -t4_zero/4
  have A := pieces_tile (show (0:I3) ≠ 1 by decide) h h (by rw [pow_two] : t4/2*(t4/2)=(t4/2)^2)
  have B := pieces_tile (show (0:I3) ≠ 2 by decide) u h v
  have C := pieces_tile (show (1:I3) ≠ 2 by decide) u h v
  exact (A.add B).add C

theorem ten : Pieces 10 (1+t5 • bad 5) := by
  rw [assemble5]
  have h : 0 < t5/2 := by linarith [t5_pos]
  have e : 0 < 1+t5 := by linarith
  have a : 0 < t5^2/4 := by nlinarith [t5_pos]
  have u : 0 < 1-t5^2/4 := by nlinarith [t5_pos,t5_bracket.2]
  have v : (1-t5^2/4)*(1+t5)=(t5/2)^2 := by
    have w := t5_zero
    unfold cubic at w
    linear_combination -w/4
  have A := pieces_tile (show (0:I3) ≠ 1 by decide) a h (by ring : t5^2/4*1=(t5/2)^2)
  have B := pieces_tile (show (0:I3) ≠ 2 by decide) u h v
  exact (((A.add B).add (one_cell 1 2 e)).add (one_cell 2 1 e))

theorem nine_terms : Pieces 9 (1+(2:ℝ) • bad 6) := by
  rw [assemble6]
  have e : (0:ℝ) < 3 := by norm_num
  have A : Pieces 4 (tile 0 1 1 1 1) := pieces_tile (by decide) (by norm_num) (by norm_num) (by norm_num)
  exact (((((A.add (one_cell 0 2 e)).add (one_cell 2 0 e)).add (one_cell 1 2 e)).add
    (one_cell 2 1 e)).add (one_cell 2 2 e))

def count (p : ℕ) := if p=4 then 12 else if p=5 then 10 else 9
theorem coordinates {p : ℕ} {r : ℝ} (h : pairAt p r) : Pieces (count p) (1+r • bad p) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact twelve
  · exact ten
  · exact nine_terms

/-- A short exact decomposition for all singular cuts, with no SOS input. -/
theorem at_kernel {p : ℕ} {r : ℝ} (h : pairAt p r) {P : Op}
    (hp : IsProjection p P) (hv : SingularAt P r) :
    Pieces (count p) (rayState p r P) ∧ Sep (rayState p r P) := by
  have u := shift (to_cut h hp hv) (coordinates h)
  have hr := at_positive h
  have e := u.scale (by positivity : 0 < (9 + (p:ℝ)*r)⁻¹)
  exact ⟨e,e.separable⟩

theorem rank_minimum {p : ℕ} {r : ℝ} (h : pairAt p r) {P : Op}
    (hp : IsProjection p P) {n : ℕ} (ha : Pieces n (rayState p r P)) : 9 ≤ n := by
  have hr := at_positive h
  have e : 0 < 9+(p:ℝ)*r := by positivity
  have H := ha.scale e
  rw [rayState,smul_smul,mul_inv_cancel₀ e.ne',one_smul] at H
  exact nine hp hr.le H

theorem exact_length6 {P : Op} (hp : IsProjection 6 P) (hv : SingularAt P 2) :
    IsLeast {n : ℕ | Pieces n (rayState 6 2 P)} 9 := by
  have h : pairAt 6 2 := Or.inr (Or.inr ⟨rfl,rfl⟩)
  exact ⟨(at_kernel h hp hv).1, fun _ hn => rank_minimum h hp hn⟩

end
end Wave.Short
#print Wave.Short.Pieces
#print axioms Wave.Short.twelve
#print axioms Wave.Short.ten
#print axioms Wave.Short.nine_terms
#print axioms Wave.Short.at_kernel
#print axioms Wave.Short.rank_minimum
#print axioms Wave.Short.exact_length6
