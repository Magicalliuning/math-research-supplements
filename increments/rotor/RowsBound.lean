import RowMode

/-!
Summation over the two halves of any translated row. The reflected half
excludes t=0. No assumptions on the arrangement of the phases.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorMode
open Finset RotorDual

def leftLabel (m : ℤ) (d : ℤ → ℕ) (t : ℕ) := if t=0 then 0 else d (m-t)

lemma leftAt {m : ℤ} (d : ℤ → ℕ) (y t : ℕ) :
    (if t=0 then 0 else rowCell m (d (m-t)) (m-t,(y:ℤ))) =
    flagA (leftLabel m d t) * jumpA y t - flagB (leftLabel m d t) * jumpB y t := by
  by_cases a : t = 0
  · simp [a,leftLabel,flagA,flagB,tag]
  · have lt : m - (t:ℤ) < m := by omega
    have x : m - (t:ℤ) - m = -(t:ℤ) := by omega
    simp [leftLabel,rowCell,x,lt,a]
    ring

lemma rightAt {m : ℤ} (d : ℤ → ℕ) (y t : ℕ) :
    rowCell m (d (m+t)) (m+t,(y:ℤ)) =
    flagA (d (m+t)) * jumpA y t + flagB (d (m+t)) * jumpB y t := by
  simp [rowCell]

lemma paired (m : ℤ) (d : ℤ → ℕ) {y : ℕ} (hy : 1 ≤ y) (L : ℕ) :
    |∑ t ∈ range L, (rowCell m (d (m+t)) (m+t,(y:ℤ)) +
      if t=0 then 0 else rowCell m (d (m-t)) (m-t,(y:ℤ)))| ≤ (2/Real.pi)/(y:ℝ) := by
  let a (t : ℕ) := flagA (d (m+t)) + flagA (leftLabel m d t)
  let b (t : ℕ) := flagB (d (m+t)) - flagB (leftLabel m d t)
  have u (t : ℕ) : |a t - 1| ≤ 1 := by
    obtain ⟨p,q⟩ := (flags (d (m+t))).1
    obtain ⟨r,s⟩ := (flags (leftLabel m d t)).1
    unfold a
    rw [abs_le]
    constructor <;> linarith
  have v (t : ℕ) : |b t| ≤ 1 := by
    obtain ⟨p,q⟩ := (flags (d (m+t))).2
    obtain ⟨r,s⟩ := (flags (leftLabel m d t)).2
    unfold b
    rw [abs_le]
    constructor <;> linarith
  apply le_of_eq_of_le _ (row_bound hy L a b u v)
  congr 1
  apply sum_congr rfl
  intro t _
  rw [rightAt,leftAt]
  unfold a b
  ring

lemma row_split (m : ℤ) (f : ℤ → ℝ) (l : ℕ) :
    ∑ x ∈ Icc (m-l) (m+l), f x =
      ∑ t ∈ range (l+1), (f (m+t) + if t=0 then 0 else f (m-t)) := by
  let C := Icc (m-(l:ℤ)) (m+l)
  have a : ∑ t ∈ range (l+1), f (m+t) = ∑ x ∈ C.filter (fun x => m ≤ x), f x := by
    apply sum_bij' (fun (t : ℕ) _ => m + (t:ℤ)) (fun x _ => (x-m).toNat)
    · intro t ht
      simp only [C,mem_range,mem_filter,mem_Icc] at ht ⊢
      omega
    · intro x hx
      simp only [C,mem_range,mem_filter,mem_Icc] at hx ⊢
      omega
    · intro t _
      omega
    · intro x hx
      have := (mem_filter.mp hx).2
      omega
    · intro t _;rfl
  have b : ∑ t ∈ range (l+1), (if t=0 then 0 else f (m-t)) =
      ∑ x ∈ C.filter (fun x => ¬m ≤ x), f x := by
    have split (t : ℕ) : (if t=0 then (0:ℝ) else f (m-t)) =
        (if t≠0 then f (m-t) else 0) := by split <;> simp_all
    simp_rw [split]
    rw [← sum_filter]
    apply sum_bij' (fun (t : ℕ) _ => m - (t:ℤ)) (fun x _ => (m-x).toNat)
    · intro t ht
      simp only [C,mem_range,mem_filter,mem_Icc] at ht ⊢
      omega
    · intro x hx
      simp only [C,mem_range,mem_filter,mem_Icc] at hx ⊢
      omega
    · intro t _
      omega
    · intro x hx
      have := (mem_filter.mp hx).2
      omega
    · intro t _;rfl
  rw [sum_add_distrib,a,b,sum_filter_add_sum_filter_not]

theorem single_row (m : ℤ) (d : Pt → ℕ) {y : ℕ} (hy : 1 ≤ y) (l : ℕ) :
    |∑ x ∈ Icc (m-l) (m+l), rowCell m (d (x,y)) (x,y)| ≤ (2/Real.pi)/(y:ℝ) := by
  rw [row_split m _ l]
  exact paired m (fun x => d (x,y)) hy _

lemma harmonic_bound {N : ℕ} (hp : 1 ≤ N) :
    ∑ j ∈ Icc 1 N, (1/(j:ℝ)) ≤ 1 + Real.log N := by
  induction N,hp using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have a : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    have b : 0 < (k:ℝ)+1 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos a b)
    rw [Real.log_div a.ne' b.ne'] at h
    have e : (k:ℝ)/((k:ℝ)+1)-1 = -(1/((k:ℝ)+1)) := by field_simp; ring
    rw [e] at h
    rw [sum_Icc_succ_top (by omega),Nat.cast_succ]
    linarith only [h,ih]

theorem rectangle (m : ℤ) (d : Pt → ℕ) {N : ℕ} (hp : 1 ≤ N) (l : ℕ) :
    |∑ y ∈ Icc 1 N, ∑ x ∈ Icc (m-l) (m+l), rowCell m (d (x,y)) (x,y)| ≤
      (2/Real.pi)*(1+Real.log N) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ y ∈ Icc 1 N, (2/Real.pi)/(y:ℝ) :=
      sum_le_sum (fun _ hy => single_row m d (mem_Icc.mp hy).1 l)
    _ = (2/Real.pi)*∑ y ∈ Icc 1 N, (1/(y:ℝ)) := by rw [mul_sum];simp [div_eq_mul_inv]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_bound hp) (by positivity)

end RotorMode
end
#print axioms RotorMode.single_row
#print axioms RotorMode.rectangle
