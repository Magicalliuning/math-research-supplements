import BabaiSeressShortAverage

/-!
# 不同起点和不同目标集的同步平均

对每个有序点对 `(x,y)` 选择一个短搬运词。平均其所有作用时，每行至少含有
一份完整的均匀遍历。这个选择独立于待平均的函数，因此可以对任意多个函数
使用同一个最终词。取 `m²` 步后，命中总数与均匀均值的上界之差至多 `|I|/m`。
-/

namespace BabaiSeressJointAverage

open Finset
open scoped Classical

variable {G X I : Type*} [Group G] [Fintype X] [Nonempty X] [MulAction G X] [Fintype I]
variable {W : ℕ → G → Prop} {D : ℕ}

private theorem descend (one : W 0 1) (mul : ∀ {j k a b}, W j a → W k b → W (j+k) (a*b))
    (move : ∀ x y : X, ∃ h, W D h ∧ h • x=y) (x₀ : I → X)
    (e : ℚ) (ep : 0≤e) (t : ℕ) (f : I → X → ℚ) (zero : ∀ i, ∑ x, f i x=0)
    (cap : ∀ i x, f i x ≤ ((Fintype.card X : ℚ)+t)*e) :
    ∃ h, W (D*t) h ∧ ∑ i, f i (h • x₀ i) ≤ Fintype.card I*((Fintype.card X : ℚ)*e) := by
  classical
  let m : ℚ := Fintype.card X
  have pos : 0 < m := by dsimp [m]; positivity
  choose p cost hit using move
  induction t generalizing f with
  | zero =>
    refine ⟨1,by simpa using one,?_⟩
    simpa using sum_le_sum (s := univ) (fun i _ => cap i (x₀ i))
  | succ t ih =>
    let F (i : I) (x : X) := (∑ z : X, ∑ y : X, f i (p z y • x))/(m*m)
    have zeroF (i : I) : ∑ x, F i x=0 := by
      simp only [F, ← sum_div]
      rw [sum_comm]
      have row (z : X) : (∑ x : X, ∑ y : X, f i (p z y • x))=0 := by
        rw [sum_comm]
        have permRow (y : X) : (∑ x : X, f i (p z y • x))=0 :=
          (Equiv.sum_comp (MulAction.toPerm (p z y)) (f i)).trans (zero i)
        simp only [permRow,sum_const_zero]
      simp [row]
    have capF (i : I) (x : X) : F i x ≤ ((Fintype.card X : ℚ)+t)*e := by
      apply (div_le_iff₀ (mul_pos pos pos)).mpr
      let u := (m+(t+1))*e
      calc
        _ = (∑ z ∈ univ.erase x, ∑ y : X, f i (p z y • x)) + ∑ y : X, f i (p x y • x) :=
          (sum_erase_add _ _ (mem_univ x)).symm
        _ ≤ (∑ _z ∈ univ.erase x, ∑ _y : X, u) + 0 := by
          apply add_le_add (sum_le_sum (fun z _ => sum_le_sum (fun y _ => by simpa [u,m] using cap i (p z y • x))))
          simp only [hit,zero,le_refl]
        _ = (m-1)*m*u := by
          simp [m,card_erase_of_mem,Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos),mul_assoc]
        _ ≤ _ := by
          change (m-1)*m*((m+(t+1))*e) ≤ (m+t)*e*(m*m)
          nlinarith only [mul_nonneg (mul_nonneg pos.le (show 0≤(t:ℚ) by positivity)) ep,
            mul_nonneg pos.le ep]
    obtain ⟨g,cg,avg⟩ := ih F zeroF capF
    let score (z y : X) := ∑ i, f i (p z y • (g • x₀ i))
    have total : (∑ z, ∑ y, score z y)=(∑ i, F i (g • x₀ i))*(m*m) := by
      simp only [F,← sum_div,div_mul_cancel₀ _ (mul_pos pos pos).ne',score]
      calc
        _ = ∑ z : X, ∑ i : I, ∑ y : X, f i (p z y • (g • x₀ i)) :=
          sum_congr rfl (fun z _ => sum_comm)
        _ = _ := sum_comm
    have pick : ∃ z y, score z y ≤ (∑ i, F i (g • x₀ i)) := by
      by_contra! bad
      have more := sum_lt_sum_of_nonempty (s := (univ : Finset X)) univ_nonempty
        (fun z _ => sum_lt_sum_of_nonempty (s := (univ : Finset X)) univ_nonempty (fun y _ => bad z y))
      rw [total] at more
      simp only [sum_const,card_univ,nsmul_eq_mul] at more
      dsimp [m] at more
      linarith only [more,show (Fintype.card X : ℚ)*(Fintype.card X*∑ i, F i (g • x₀ i))=
        (∑ i, F i (g • x₀ i))*((Fintype.card X : ℚ)*Fintype.card X) by ring]
    obtain ⟨z,y,low⟩ := pick
    exact ⟨p z y*g,by simpa [Nat.mul_succ,Nat.add_comm] using mul (cost z y) cg,
      by simpa only [score,mul_smul] using low.trans avg⟩

theorem short_simultaneous_hits (one : W 0 1) (mul : ∀ {j k a b}, W j a → W k b → W (j+k) (a*b))
    (move : ∀ x y : X, ∃ h, W D h ∧ h • x=y) (x₀ : I → X) (B : I → Finset X) :
    ∃ h, W (D*Fintype.card X^2) h ∧
      Fintype.card X*(univ.filter (fun i => h • x₀ i ∈ B i)).card ≤ (∑ i, (B i).card)+Fintype.card I := by
  classical
  let m : ℚ := Fintype.card X
  have pos : 0 < m := by dsimp [m]; positivity
  let f (i : I) (x : X) : ℚ := (if x ∈ B i then m else 0)-(B i).card
  have zero (i : I) : ∑ x, f i x=0 := by
    simp [f,sum_sub_distrib,m,mul_comm]
  have cap (i : I) (x : X) : f i x ≤ ((Fintype.card X : ℚ)+(Fintype.card X^2:ℕ))*(1/m) := by
    have small : f i x ≤ m := by dsimp [f]; split_ifs <;> linarith
    apply small.trans
    push_cast
    change m ≤ (m+m^2)*(1/m)
    rw [← mul_div_assoc,mul_one,le_div_iff₀ pos]
    nlinarith
  obtain ⟨h,cost,low⟩ := descend one mul move x₀ _ (by positivity) _ f zero cap
  refine ⟨h,cost,?_⟩
  have norm : m*(1/m)=1 := by field_simp
  change (∑ i, f i (h • x₀ i)) ≤ Fintype.card I*(m*(1/m)) at low
  rw [norm,mul_one] at low
  simp only [f,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul] at low
  have rat : (Fintype.card X : ℚ)*(univ.filter (fun i => h • x₀ i ∈ B i)).card ≤
      (∑ i, ((B i).card : ℚ))+Fintype.card I := by dsimp [m] at low; linarith
  exact_mod_cast rat

/-- On a transitive orbit there is a short word agreeing with a prescribed
map in at most one place, even after an arbitrary change of the starting points. -/
theorem short_at_most_one [DecidableEq X] (one : W 0 1) (mul : ∀ {j k a b}, W j a → W k b → W (j+k) (a*b))
    (move : ∀ x y : X, ∃ h, W D h ∧ h • x=y) (start target : X → X) :
    ∃ h, W (D*(2*Fintype.card X^2)) h ∧
      (univ.filter (fun i => h • start i=target i)).card≤1 := by
  classical
  let m : ℚ := Fintype.card X
  have pos : 0 < m := by dsimp [m]; positivity
  let e := 1/(2*m)
  let f (i x : X) : ℚ := (if x=target i then m else 0)-1
  have zero (i : X) : ∑ x, f i x=0 := by simp [f,sum_sub_distrib,m]
  have cap (i x : X) : f i x≤((Fintype.card X : ℚ)+(2*Fintype.card X^2:ℕ))*e := by
    have small : f i x ≤ m := by dsimp [f]; split_ifs <;> linarith
    apply small.trans
    push_cast
    change m≤(m+2*m^2)*(1/(2*m))
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨h,cost,low⟩ := descend one mul move start e (by dsimp [e]; positivity) _ f zero cap
  have half : m*e=1/2 := by dsimp [e]; field_simp
  change (∑ i, f i (h • start i)) ≤ m*(m*e) at low
  rw [half] at low
  simp only [f,sum_sub_distrib,← sum_filter,sum_const,card_univ,nsmul_eq_mul,mul_one] at low
  refine ⟨h,cost,?_⟩
  by_contra! bad
  have large : (2:ℚ)≤(univ.filter (fun i => h • start i=target i)).card := by exact_mod_cast bad
  change ((univ.filter (fun i => h • start i=target i)).card:ℚ)*m-m ≤ m*(1/2) at low
  nlinarith only [mul_le_mul_of_nonneg_right large pos.le,low,pos]

/-- If the upper bound is below the orbit size, every hit is excluded. -/
theorem zero_hits {ι Y : Type*} [Fintype ι] [Fintype Y] {f : ι → Y}
    (B : ι → Finset Y) (cap : (∑ i, (B i).card)+Fintype.card ι<Fintype.card Y)
    (bound : Fintype.card Y*(univ.filter (fun i => f i∈B i)).card≤
      (∑ i, (B i).card)+Fintype.card ι) : ∀ i, f i∉B i := by
  intro i hi
  have pos := Finset.card_pos.mpr (show (univ.filter (fun j => f j∈B j)).Nonempty from
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
  exact cap.not_ge ((Nat.le_mul_of_pos_right _ pos).trans bound)

end BabaiSeressJointAverage

#print axioms BabaiSeressJointAverage.short_simultaneous_hits
