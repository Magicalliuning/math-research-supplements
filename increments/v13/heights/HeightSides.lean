import HeightBox
import ThreeLowest

/-! Tilted three-position upper bound for the height of any given label.
The threshold form avoids sorting in the verifier. -/
open V13.Orbit V13.ShortFan V13.Screen
namespace V13.Barrier

variable {ι : Type} [Fintype ι]

def price (P : ι → IP) (L : ι → ℤ) (u : IP) (N : ℤ) (i : ι) :=
  N*L i - evalI u (P i)

def top (f : ι → ℤ) (t : ℤ) := 3*t + ∑ i, max 0 (f i-t)

def budget (P : ι → IP) (T : Rect) (L : ι → ℤ) (u : IP) (N t : ℤ) (r : ι) :=
  4*supportI T u - evalI u (P r) + top (price P L u N) t

theorem above (f : ι → ℤ) (t : ℤ) {i j k : ι} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    f i+f j+f k ≤ top f t := by
  classical
  have non (a : ι) : 0 ≤ max 0 (f a-t) := le_max_left _ _
  have e := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun a => max 0 (f a-t))
    (Finset.subset_univ ({i,j,k} : Finset ι)) (fun a _ _ => non a)
  rw [Finset.sum_insert (by simp [ij,ik]),Finset.sum_insert (by simp [jk]),
    Finset.sum_singleton] at e
  unfold top
  omega

noncomputable section
variable {v : ι → E} {P : ι → IP} {a b c : E} {T : Rect}
  {r : ι} {L : ι → ℤ} {N : ℤ}

theorem tilted (size : 3 ≤ Fintype.card ι) (h : View P v a b)
    (mem : inBox v a b T) (low : ∀ i, -ht v c i ≤ L i)
    (pos : 0 < N) (u : IP) (t : ℤ) (r : ι) :
    (N:ℝ)*ht v c r ≤ budget P T L u N t r := by
  let f := (N:ℝ) • c + (u.1:ℝ) • a + (u.2:ℝ) • b
  let q := level u (inner ℝ a (centroid (hull v))) (inner ℝ b (centroid (hull v)))
  have eq (i) : inner ℝ f (v i-centroid (hull v)) =
      (N:ℝ)*ht v c i + evalI u (P i)-q := by
    simp only [f,q,ht,spoke,level,real_inner_smul_left,inner_add_left,inner_sub_right,
      h.first,h.second,evalI,Int.cast_add,Int.cast_mul]
    ring
  have lim (i) : -inner ℝ f (v i-centroid (hull v)) ≤ price P L u N i + q := by
    rw [eq,price,Int.cast_sub,Int.cast_mul]
    have po : 0 ≤ (N:ℝ) := by exact_mod_cast pos.le
    linarith only [mul_le_mul_of_nonneg_left (low i) po]
  obtain ⟨i,j,k,ij,ik,jk,_,_,le⟩ := Weight.tripleNecessary h.body size f r
  have big : (price P L u N i:ℝ)+price P L u N j+price P L u N k ≤
      (top (price P L u N) t:ℝ) := by exact_mod_cast above (price P L u N) t ij ik jk
  rw [eq r] at le
  have cost : q ≤ supportI T u := cap u mem
  rw [budget,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  linarith only [big,cost,lim i,lim j,lim k,le]

end
end V13.Barrier
#print axioms V13.Barrier.above
#print axioms V13.Barrier.tilted
