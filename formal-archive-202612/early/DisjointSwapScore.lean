import Mathlib

/-! Mixed change in a quadratic assignment after two disjoint swaps. Both
matrices are symmetric. Ordered pairs are used, so the formula has factor 2. -/
namespace DisjointSwapScore
variable {α : Type*} [Fintype α] [DecidableEq α]

def orderedScore (w d : α → α → ℤ) (p : α → α) : ℤ :=
  ∑ i, ∑ j, w i j * d (p i) (p j)

def delta (f : α → α → ℤ) (a b c d : α) : ℤ :=
  f a c - f a d - f b c + f b d

def sign (a b i : α) : ℤ :=
  (if i = a then 1 else 0) - (if i = b then 1 else 0)

set_option maxHeartbeats 1600000 in
omit [Fintype α] in
private theorem entry (D : α → α → ℤ) (sym : ∀ i j, D i j = D j i) (a b c d i j : α)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    let s := Equiv.swap a b
    let t := Equiv.swap c d
    D (s (t i)) (s (t j)) - D (s i) (s j) - D (t i) (t j) + D i j =
      (sign a b i * sign c d j + sign c d i * sign a b j) * delta D a b c d := by
  have classify (x : α) : x = a ∨ x = b ∨ x = c ∨ x = d ∨ (x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d) := by
    by_cases ha : x = a <;> by_cases hb : x = b <;> by_cases hc : x = c <;> by_cases hd : x = d <;> tauto
  have ba := ab.symm
  have ca := ac.symm
  have da := ad.symm
  have cb := bc.symm
  have db := bd.symm
  have dc := cd.symm
  have cab := sym c a
  have dab := sym d a
  have cbb := sym c b
  have dbb := sym d b
  clear sym
  dsimp only
  rcases classify i with hi | hi | hi | hi | ⟨ia,ib,ic,id'⟩ <;>
    rcases classify j with hj | hj | hj | hj | ⟨ja,jb,jc,jd⟩ <;>
    clear classify <;> subst_vars <;> simp_all [Equiv.swap_apply_def,sign,delta] <;> ring

private theorem sign_sum (a b : α) (f : α → ℤ) :
    (∑ i, f i * sign a b i) = f a - f b := by
  simp [sign,mul_sub,Finset.sum_sub_distrib,mul_ite]

private theorem pairs (W : α → α → ℤ) (a b c d : α) :
    (∑ i, ∑ j, W i j * sign a b i * sign c d j) = delta W a b c d := by
  have inner (i : α) :
      (∑ j, W i j * sign a b i * sign c d j) = (W i c-W i d)*sign a b i := by
    calc
      _ = W i c * sign a b i - W i d * sign a b i := sign_sum c d _
      _ = _ := by ring
  simp only [inner,sign_sum,delta]
  ring

theorem mixed (W D : α → α → ℤ) (hw : ∀ i j, W i j = W j i) (hd : ∀ i j, D i j = D j i)
    (a b c d : α) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    let s := Equiv.swap a b
    let t := Equiv.swap c d
    orderedScore W D (s ∘ t) - orderedScore W D s - orderedScore W D t + orderedScore W D id =
      2 * delta W a b c d * delta D a b c d := by
  dsimp only
  have local_sum (i j : α) := congrArg (W i j * ·) (entry D hd a b c d i j ab ac ad bc bd cd)
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset α)) rfl
    (fun i _ => Finset.sum_congr (s₁ := (Finset.univ : Finset α)) rfl (fun j _ => local_sum i j))
  simp only [mul_sub,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib] at h
  unfold orderedScore
  simp only [Function.comp_apply,id_eq]
  rw [h]
  simp only [←mul_assoc,mul_add,Finset.sum_add_distrib,←Finset.sum_mul,pairs]
  unfold delta
  rw [hw c a,hw c b,hw d a,hw d b]
  ring

variable {γ : Type*} [Fintype γ]

def squaredDistance (p : α → γ → ℤ) (a b : α) : ℤ :=
  ∑ k, (p a k-p b k)^2

def crossDot (p : α → γ → ℤ) (a b c d : α) : ℤ :=
  ∑ k, (p a k-p b k)*(p c k-p d k)

omit [Fintype α] [DecidableEq α] in
theorem distance_delta (p : α → γ → ℤ) (a b c d : α) :
    delta (squaredDistance p) a b c d = -2 * crossDot p a b c d := by
  classical
  simp only [delta,squaredDistance,crossDot,←Finset.sum_sub_distrib,←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem mixed_squared (W : α → α → ℤ) (P : α → γ → ℤ) (hw : ∀ i j, W i j = W j i)
    (a b c d : α) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    let q := orderedScore W (squaredDistance P)
    let s := Equiv.swap a b
    let t := Equiv.swap c d
    q (s ∘ t) - q s - q t + q id = -4 * delta W a b c d * crossDot P a b c d := by
  dsimp only
  have same (i j : α) : squaredDistance P i j = squaredDistance P j i := by
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [mixed W (squaredDistance P) hw same a b c d ab ac ad bc bd cd,distance_delta]
  ring

#print axioms mixed
#print axioms distance_delta
#print axioms mixed_squared
end DisjointSwapScore
