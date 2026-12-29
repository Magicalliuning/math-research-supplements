import Envelope
noncomputable section
namespace Clone2.Bounds
open scoped RealInnerProductSpace

theorem nested {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P D : Projector E) (z : E) (n : ℕ)
    (v : E) (hv : v ∈ space (twist D P) (seed P z) n) : P.f v = v := by
  rw [show seed P z = P.f ((2:ℝ) • z) from (map_smul P.f _ _).symm] at hv
  exact compress_range D P _ n v hv

section
variable {I : Type*} {E : I → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  (P D : ∀ i, Projector (E i)) (z : ∀ i, E i) (j : I → ℝ) (w : ℝ)

def fullSet : Set ℝ :=
  {r | r = w ∨ ∃ i, ∃ y : E i, (P i).f y = y ∧ r = rating (D i) (z i) (j i) y}

def trials (n : ℕ) : Set ℝ :=
  {r | r = w ∨ ∃ i, ∃ y ∈ space (twist (D i) (P i)) (seed (P i) (z i)) n,
    r = rating (D i) (z i) (j i) y}

theorem trial_subset (n : ℕ) : trials P D z j w n ⊆ fullSet P D z j w := by
  rintro r (h|⟨i,y,hy,he⟩)
  · exact Or.inl h
  · exact Or.inr ⟨i,y,nested _ _ _ _ y hy,he⟩

theorem trial_mono : Monotone (trials P D z j w) := by
  intro n m hnm
  rintro r (h|⟨i,y,hy,he⟩)
  · exact Or.inl h
  · exact Or.inr ⟨i,y,space_le _ _ hnm hy,he⟩

theorem uniform_family (n : ℕ) (hz : ∀ i, 0 < en (z i))
    (hb : BddAbove (fullSet P D z j w)) (hw : (2+floorBeta)/8 ≤ w) :
    sSup (trials P D z j w n) ≤ sSup (fullSet P D z j w) ∧
    sSup (fullSet P D z j w) ≤ sSup (trials P D z j w n) + tolerance floorBeta n := by
  have base : w ∈ trials P D z j w n := Or.inl rfl
  have ha : 1 < floorBeta := by norm_num [floorBeta]
  have inc := trial_subset P D z j w n
  apply sup_envelope n ha (hw.trans (le_csSup (hb.mono inc) base)) ⟨w,base⟩ inc hb
  rintro r (rfl|⟨i,y,hy,rfl⟩) hr
  · exact ⟨_,base,le_add_of_nonneg_right (tolerance_pos ha n).le⟩
  · obtain ⟨v,hv,_,h⟩ := ritz_uniform (P i) (D i) (z i) (j i) (hz i) n hy ha hr
    exact ⟨_,Or.inr ⟨i,v,hv,rfl⟩,h⟩

theorem eight (hz : ∀ i, 0 < en (z i))
    (hb : BddAbove (fullSet P D z j w)) (hw : (2+floorBeta)/8 ≤ w) :
    0 ≤ sSup (fullSet P D z j w) - sSup (trials P D z j w 8) ∧
    sSup (fullSet P D z j w) - sSup (trials P D z j w 8) < 1/10^11 := by
  obtain ⟨h₁,h₂⟩ := uniform_family P D z j w 8 hz hb hw
  exact ⟨sub_nonneg.mpr h₁,by linarith only [h₂,concrete.2]⟩

end
end Clone2.Bounds
