import Peak

/-!
# Two peak products along one direction, incident or disjoint
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset
namespace QuquintPeak
noncomputable section

lemma lineCap (p : F2 → ℝ) (hn : ∑ i, p i = 1) {u} (hu : u ≠ 0) (x : F2) :
    R p u x ^ 2 ≤ 2 * (c p + 2*(col p u+col p (u+u))) - 1/3 := by
  let A := (shifts u).image (fun v => x+v)
  have card : A.card = 5 := by
    unfold A
    rw [card_image_of_injective _ (add_right_injective x),size hu]
  have h (y) (hy : y ∈ A) : R p u y = R p u x := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact permR _ _ _ _ hv
  have hx : (∑ y ∈ A, (R p u y - 1/6)^2) = 5*(R p u x - 1/6)^2 := by
    rw [sum_congr rfl (fun y hy => congrArg (fun z : ℝ => (z-1/6)^2) (h y hy)),
      sum_const,card,nsmul_eq_mul]
    norm_num
  have hle : (∑ y ∈ A, (R p u y - 1/6)^2) ≤ ∑ y, (R p u y - 1/6)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have e (y) : (R p u y - 1/6)^2 = (R p u y)^2 - 1/3*R p u y+1/36 := by ring
  rw [hx] at hle
  have rhs : (∑ y, (R p u y - 1/6)^2) =
      5*(c p+2*(col p u+col p (u+u))) - 5/3+25/36 := by
    simp_rw [e]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,first_moment p hn hu,row_moment p hu,
        sum_const,card_univ,show Fintype.card F2=25 by simp [F2,ZMod.card],nsmul_eq_mul]
    norm_num
  rw [rhs] at hle
  linarith only [hle,sq_nonneg (R p u x - 1/3)]

lemma compete (p : F2 → ℝ) (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    {u} (hu : u ≠ 0) {v w} (hv : v ∈ shifts u) (hw : w ∈ shifts u)
    (a : v ≠ 0) (b : w ≠ 0) (e : v ≠ w) (x : F2) :
    p x*p (x+v) + p x*p (x+w) ≤ c p/2 + (col p u+col p (u+u)) - 1/12 := by
  have sub : ({(0:F2),v,w} : Finset F2) ⊆ shifts u := by
    simp [insert_subset_iff,hv,hw,show (0:F2) ∈ shifts u from mem_insert_self _ _]
  have le : p x + p (x+v) + p (x+w) ≤ R p u x := by
    have g := sum_le_sum_of_subset_of_nonneg (f := fun y => p (x+y)) sub (fun _ _ _ => hp _)
    rw [sum_insert (by simp [Ne.symm a,Ne.symm b]),sum_pair e,add_zero,← add_assoc] at g
    exact g
  have sm := pow_le_pow_left₀ (add_nonneg (add_nonneg (hp _) (hp _)) (hp _)) le 2
  linarith only [lineCap p hn hu x,sm,sq_nonneg (p x - p (x+v) - p (x+w))]

theorem jointPeak (p : F2 → ℝ) (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    {u : F2} (hu : u ≠ 0) {a b : ℝ} (ha : maxOn p u a) (hb : maxOn p (u+u) b) :
    a+b ≤ 21/40*c p - 99/20000 ∨ a+b ≤ c p/2 + (col p u+col p (u+u)) - 1/12 := by
  obtain ⟨x,rfl⟩ := ha.1
  obtain ⟨y,rfl⟩ := hb.1
  have aux : u+u ≠ 0 ∧ u ≠ u+u ∧ u ≠ -(u+u) ∧ -u ≠ u+u ∧ -u ≠ -(u+u) := by
    have m : ∀ z : F2, z ≠ 0 → z+z ≠ 0 ∧ z ≠ z+z ∧ z ≠ -(z+z) ∧
      -z ≠ z+z ∧ -z ≠ -(z+z) := by decide
    exact m u hu
  obtain ⟨h2,he,hf,hg,hh⟩ := aux
  have hd : u ∈ shifts u ∧ -u ∈ shifts u ∧ u+u ∈ shifts u ∧ -(u+u) ∈ shifts u := by
    rw [shifts,toFour hu]
    simp
  obtain ⟨u1,u2,u3,u4⟩ := hd
  by_cases e : x=y
  · subst y
    exact Or.inr (compete p hp hn hu u1 u3 hu h2 he x)
  by_cases f : x=y+(u+u)
  · right
    have z := compete p hp hn hu u1 u4 hu (neg_ne_zero.mpr h2) hf x
    rw [show x+ -(u+u)=y by rw [f]; abel] at z
    rw [← f,mul_comm (p y)]
    exact z
  by_cases g : x+u=y
  · right
    have z := compete p hp hn hu u2 u3 (neg_ne_zero.mpr hu) h2 hg y
    rw [show y+ -u=x by rw [← g]; abel] at z
    rw [g,mul_comm (p x)]
    exact z
  by_cases j : x+u=y+(u+u)
  · right
    have z := compete p hp hn hu u2 u4 (neg_ne_zero.mpr hu) (neg_ne_zero.mpr h2) hh (x+u)
    rw [show x+u+ -u=x by abel,show x+u+ -(u+u)=y by rw [j]; abel] at z
    rw [← j,mul_comm (p x),mul_comm (p y)]
    exact z
  exact Or.inl (diffuse p hn _ _ _ _ (by simpa using hu) e f g j (by simpa using h2))

end
end QuquintPeak
