import Terms
namespace Block

def coeff : List Term → ℕ → ℤ
  | [], _ => 0
  | t::l, i => (if i = loc t.1 then t.2 else 0) + coeff l i

theorem coeff_le (l : List Term) (i : ℕ) :
    (coeff l i).natAbs ≤ (l.map weight).sum := by
  induction l with
  | nil => simp [coeff]
  | cons t l h =>
    rw [coeff,List.map_cons,List.sum_cons]
    apply (Int.natAbs_add_le _ _).trans
    exact Nat.add_le_add (by split <;> simp [weight]) h

noncomputable section

open Finset
open scoped Classical

def lookup (i : ℕ) : Idx :=
  if h : ∃ m : Idx, deg m ≤ 4 ∧ loc m = i then h.choose else (0,0,0,0,0)

theorem fetch (m : Idx) (hm : deg m ≤ 4) : lookup (loc m) = m := by
  have h : ∃ k : Idx, deg k ≤ 4 ∧ loc k = loc m := ⟨m,hm,rfl⟩
  rw [lookup,dif_pos h]
  exact code_eq h.choose_spec.1 hm h.choose_spec.2

theorem collect (l : List Term) (x : Input) (h : ∀ a ∈ l, deg a.1 ≤ 4) :
    (l.map block).sum = ∑ i ∈ range 401, coeff l i * (B:ℤ)^i ∧
    (l.map (ev x)).sum = ∑ i ∈ range 401, (coeff l i:ℝ) * val x (lookup i) := by
  induction l with
  | nil => simp [coeff]
  | cons t l ih =>
    have m := h t (by simp)
    have z : loc t.1 ∈ range 401 := by
      simp only [mem_range,loc];unfold deg at m;omega
    obtain ⟨a,b⟩ := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    simp only [List.map_cons,List.sum_cons,a,b,coeff,Int.cast_add,add_mul,sum_add_distrib,
      apply_ite (Int.cast (R := ℝ)),Int.cast_zero,ite_mul,zero_mul,sum_ite_eq',if_pos z,fetch _ m]
    exact ⟨rfl,rfl⟩

theorem reflect_bound (n : ℕ) (f : ℕ → ℤ) (g : ℕ → ℝ)
    (h : ∀ i, (f i).natAbs < half) (k : ∀ i, |g i| ≤ 1) :
    |∑ i ∈ range n, (f i:ℝ)*g i| ≤
      (scan n (∑ i ∈ range n, f i*(B:ℤ)^i) : ℝ) := by
  induction n generalizing f g with
  | zero => simp [scan]
  | succ n ih =>
    have a := ih (fun i => f (i+1)) (fun i => g (i+1))
      (fun i => h _) (fun i => k _)
    have eq : ∑ i ∈ range (n+1), f i*(B:ℤ)^i =
        f 0 + (B:ℤ) * ∑ i ∈ range n, f (i+1)*(B:ℤ)^i := by
      rw [sum_range_succ',pow_zero,mul_one,add_comm,mul_sum]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [pow_succ]; ring
    rw [eq,scan,(digit (h 0) _).1,(digit (h 0) _).2,Nat.cast_add,sum_range_succ',add_comm]
    apply (abs_add_le _ _).trans
    apply add_le_add _ a
    rw [abs_mul,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (k 0)

theorem unpack {x : Input} {p : Pack} {y : ℝ} (v : Valid x 4 p y) (small : p.w < half) :
    |y| ≤ (scan 401 p.n : ℝ) := by
  obtain ⟨l,h,b,c,d⟩ := v
  obtain ⟨j,k⟩ := collect l x h
  rw [← d,← b,j,k]
  apply reflect_bound _ _ _ _ (fun _ => val_bound _ _)
  intro i
  exact (coeff_le l i).trans_lt (c ▸ small)

end
end Block
