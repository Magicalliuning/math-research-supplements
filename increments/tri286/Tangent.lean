import Bootstrap

/-!
Take the supporting line of the two-output sum at n.
Evaluate it at the integer m = n + T(n), i.e. the uncentered rate itself.
The discrepancy between the rate and n then enters as an exact square.
-/
namespace Tri286
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1

def mass (r : ℕ → ℕ) (k n : ℕ) : ℕ :=
  2*(∑ i ∈ (range n).filter (fun i => i < r i), (n-(i+k*(r i-i))))

def both (r : ℕ → ℕ) (n : ℕ) : ℕ := mass r 1 n+2*mass r 2 n

lemma growth_control {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (K : ℕ) (upper : ∀ n : ℕ, flux r 0 0 n ≤ (K:ℤ)*n)
    (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |(both r n:ℝ)-(n:ℝ)^2| ≤ ε*n^2 + B*(n+1) := by
  let U (n : ℕ) := (range n).filter (fun i => i < r i)
  let d (i : ℕ) := r i-i
  have hu (n i : ℕ) : i ∈ U n ↔ i < n ∧ i ∈ U (i+1) := by simp [U]
  have hi (n i : ℕ) (h : i ∈ U n) : i < r i := (mem_filter.mp h).2
  have left := left_weight_Y U hu ∅ (notMem_empty _) d
    (fun n i h => ⟨by have := hi n i h; dsimp [d]; omega,notMem_empty _⟩)
    (by
      intro n i h j h' e
      have := hi n i h
      have := hi n j h'
      dsimp [d] at e
      exact projection_inj_Y r hr i j (Or.inl (by omega)))
  simp only [both,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  refine projection_control (mass r 0) (mass r 1) (mass r 2) (2*K) (by simp [mass]) ?_ ?_ ?_ ?_ ε he
  · intro p a
    have h := left p a 1
    simp only [U,d,one_mul,card_empty,sum_empty,mul_zero,zero_mul,add_zero] at h
    simp only [mass,zero_mul,one_mul,add_zero]
    omega
  · intro a p
    have h := left a p 2
    simp only [U,d,card_empty,sum_empty,mul_zero,zero_mul,add_zero] at h
    simp only [mass,zero_mul,add_zero]
    omega
  · simp only [mass,zero_mul,add_zero]
    apply right_weight_Y U hu 2 d (fun i => 2*r i-i) (fun i => i+1-r i)
    · intro i j e
      have := (hr i).1
      have := (hr j).1
      exact projection_inj_Y r hr i j (Or.inr (by dsimp at e; omega))
    · intro n i h
      have := hi n i h
      dsimp [d]
      omega
    · intro n i h
      simp [U] at h
      have := (hr i).1
      omega
    · intro n i h j h' e
      simp [U] at h h'
      exact projection_inj_Y r hr i j (Or.inl (by dsimp at e; omega))
  · intro n
    have h := upper n
    unfold flux at h
    rw [← sum_filter] at h
    simp only [term,add_zero,sum_sub_distrib,← Nat.cast_sum] at h
    simp only [mass,one_mul,zero_mul,add_zero,Nat.mul_assoc]
    omega

lemma mass_extend (r : ℕ → ℕ) (k n b : ℕ) (h : n ≤ b) :
    (mass r k n:ℤ) = ∑ i ∈ range b, if i < r i then
       2*((n-(i+k*(r i-i)) : ℕ) : ℤ) else 0 := by
  rw [← sum_filter,← mul_sum, ← Nat.cast_sum]
  unfold mass
  rw [Nat.cast_mul,Nat.cast_ofNat]
  congr 2
  apply sum_subset (filter_subset_filter _ (range_mono h))
  intro i hi hn
  have := (mem_filter.mp hi).2
  simp at hn
  have := not_lt.mp (fun e : i < n => by have := hn e; omega)
  omega

lemma tangent_cell (r : ℕ → ℕ) (n m i : ℕ) :
    (if i < r i then 2*((n-(i+1*(r i-i)) : ℕ) : ℤ) else 0) +
    2*(if i < r i then 2*((n-(i+2*(r i-i)) : ℕ) : ℤ) else 0) +
    2*((m:ℤ)-n)*(if i<n then rate r n i else 0) ≤
    (if i < r i then 2*((m-(i+1*(r i-i)) : ℕ) : ℤ) else 0) +
    2*(if i < r i then 2*((m-(i+2*(r i-i)) : ℕ) : ℤ) else 0) := by
  simp only [rate,one_mul]
  split_ifs <;> simp <;> omega

lemma tangent_bound (r : ℕ → ℕ) (n m : ℕ) :
    (both r n:ℤ)+2*((m:ℤ)-n)*(tilt r n+n) ≤ both r m := by
  have hr : (∑ i ∈ range (n+m), if i<n then rate r n i else 0) = tilt r n+n := by
    have hf : (range (n+m)).filter (fun i => i<n) = range n := by
      ext i
      simp
      omega
    rw [← sum_filter,hf,tilt,sub_add_cancel]
  have b := sum_le_sum (s:=range (n+m)) (fun i _ => tangent_cell r n m i)
  rw [sum_add_distrib,sum_add_distrib, ← mul_sum, ← mul_sum,hr,sum_add_distrib,← mul_sum] at b
  simp only [both,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [mass_extend r 1 n (n+m) (by omega), mass_extend r 2 n (n+m) (by omega),
    mass_extend r 1 m (n+m) (by omega), mass_extend r 2 m (n+m) (by omega)]
  exact b

lemma tangent_square (r : ℕ → ℕ) (n : ℕ) :
    ∃ m : ℕ, m ≤ 3*n ∧ (tilt r n:ℝ)^2 ≤
      ((both r m:ℝ)-(m:ℝ)^2)-((both r n:ℝ)-(n:ℝ)^2) := by
  have hb (i : ℕ) : 0 ≤ rate r n i ∧ rate r n i ≤ 3 := by
    dsimp [rate]
    split_ifs <;> omega
  have hl := sum_nonneg (s:=range n) (fun i _ => (hb i).1)
  have hu := sum_le_sum (s:=range n) (fun i _ => (hb i).2)
  rw [sum_const,card_range,nsmul_eq_mul] at hu
  let m := (tilt r n+n).toNat
  have eq : (m:ℤ) = tilt r n+n := by dsimp [m,tilt]; omega
  refine ⟨m,by unfold tilt at eq; omega,?_⟩
  have h := tangent_bound r n m
  rw [← eq] at h
  have he : tilt r n = (m:ℤ)-n := by omega
  rw [he]
  have ht : ((m:ℤ)-n)^2 ≤
      ((both r m:ℤ)-(m:ℤ)^2)-((both r n:ℤ)-(n:ℤ)^2) := by linarith
  exact_mod_cast ht

end Tri286
