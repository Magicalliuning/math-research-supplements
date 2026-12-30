import TriangleCycle

noncomputable section
open Set
namespace SquareFan
variable {g : Plane → ℝ} {x p q : Plane} {m : ℝ}

def signs (g : Plane → ℝ) (x p q : Plane) : Func3 :=
  fun u v w => face g x q p u v w + face g x (-q) p u v w +
    face g x q (-p) u v w + face g x (-q) (-p) u v w

lemma signs_cont (hg : Continuous g) (x p q : Plane) : Reg3 (signs g x p q) :=
  (((face_cont hg x q p).add (face_cont hg x (-q) p)).add (face_cont hg x q (-p))).add
    (face_cont hg x (-q) (-p))

lemma signs_value (hg : Continuous g) (x p q : Plane) :
    tri (signs g x p q) =
      T g x q p + T g x (-q) p + T g x q (-p) + T g x (-q) (-p) := by
  have h₁ := face_cont hg x q p
  have h₂ := face_cont hg x (-q) p
  have h₃ := face_cont hg x q (-p)
  have h₄ := face_cont hg x (-q) (-p)
  unfold signs T
  rw [tri_add (f := fun u v w => face g x q p u v w + face g x (-q) p u v w +
        face g x q (-p) u v w) ((h₁.add h₂).add h₃) h₄,
    tri_add (f := fun u v w => face g x q p u v w + face g x (-q) p u v w) (h₁.add h₂) h₃,
    tri_add h₁ h₂]

lemma signs_step (hx : x ∈ Q) (h : Test x g m) (hp : p ∈ Q) (hq : q ∈ Q)
    (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a+b+c+d=1) :
    3*m ≤ face g x (-q) p (a+c) d b + face g x q (-p) c (b+d) a +
      face g x (-q) (-p) a b (c+d) :=
  h _ (blend_in hx (Q_neg hq) hp (add_nonneg ha hc) hd hb (by linarith only [hs]))
    _ (blend_in hx hq (Q_neg hp) hc (add_nonneg hb hd) ha (by linarith only [hs]))
    _ (blend_in hx (Q_neg hq) (Q_neg hp) ha hb (add_nonneg hc hd) (by linarith only [hs]))
    (four_sum x p q a b c d hs)

theorem four_test (hg : Continuous g) (hx : x ∈ Q) (h : Test x g m) (hp : p ∈ Q)
    (hq : q ∈ Q) :
    4*m ≤ T g x q p + T g x (-q) p + T g x q (-p) + T g x (-q) (-p) := by
  rw [← signs_value hg]
  apply tetra_bound (signs_cont hg x p q)
  intro a b c d ha hb hc hd hs
  have h₁ := signs_step hx h hp hq a b c d ha hb hc hd hs
  have h₂ := signs_step hx h hp (Q_neg hq) a b c d ha hb hc hd hs
  have h₃ := signs_step hx h (Q_neg hp) hq a b c d ha hb hc hd hs
  have h₄ := signs_step hx h (Q_neg hp) (Q_neg hq) a b c d ha hb hc hd hs
  simp only [neg_neg] at h₂ h₃ h₄
  unfold signs
  linarith only [h₁,h₂,h₃,h₄]

theorem square_bound (hg : Continuous g) (hx : x ∈ Q) (h : Test x g m) :
    4*m ≤ budget x.1 x.2 (T g x east north) (T g x north (-east))
      (T g x (-east) (-north)) (T g x (-north) east) (T g x east (-east))
      (T g x north (-north)) := by
  apply assemble _ _ _ _ _ _ _ _ _ hx.1 hx.2
  · have ht := four_test hg hx h north_in east_in
    rw [T_flip g x north (-east),T_flip g x (-north) east] at ht
    linarith only [ht]
  · exact diagonal_test hg hx h east_in
  · exact diagonal_test hg hx h north_in
  · exact edges_test hg hx h east_in north_in
  · rw [T_flip g x north east,T_flip g x (-north) (-east)]
    exact edges_test hg hx h north_in east_in
  · have ht := edges_test hg hx h east_in (Q_neg north_in)
    rw [neg_neg,T_flip g x (-north) east,T_flip g x north (-east)] at ht
    linarith only [ht]
  · have ht := edges_test hg hx h north_in (Q_neg east_in)
    rwa [neg_neg] at ht

#print axioms four_test
#print axioms square_bound
end SquareFan
