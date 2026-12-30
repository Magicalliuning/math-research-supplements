import Gaps

/-! Explicit paired construction. The four gap choices are the four
adjacency patterns at the active pair. Compare Mozhui–Krishna (2025),
and the additional permutation in Colbrook–Drysdale (2026), Lemma 6.1. -/

namespace Words6.EvenSide.Construction
open scoped Classical

variable {R : Type} {k N : ℕ} (E : Port k → R → Prop) (lab : R → ℕ)

theorem parity (x : Port k) (r : R) (i j : ℕ) : levelL x i ≠ levelR E r j := by
  unfold levelL levelR gap
  split_ifs <;> omega

theorem initially (lt : ∀ r, lab r < N)
    (x : Port k) (r : R) (i : ℕ) :
    locR E lab N r 0 < locL N x i := by
  have cap := zero_low E lab N r
  have a := Nat.mul_le_mul_right N (l_range x i).2.2
  have pos := lt r
  unfold locL stamp
  omega

theorem cross_apart (big : 2*k ≤ N) (lt : ∀ r, lab r < N) (x : Port k) (r : R) :
    Apart (k+1) (locL N x) (locR E lab N r) := by
  intro i j
  by_cases z : j.val = 0
  · rw [z]; exact ne_of_gt (initially E lab lt x r _)
  simp only [locR,z,↓reduceIte]
  exact fun e => parity E x r i.val j.val (stamp_inj (idL_lt big x) (lt r) e).1

/-- At the active pair the right position lies between the two copies
of the selected left letter precisely in the two adjacent patterns. -/
theorem active (x : Port k) (r : R) :
    E x r ↔ levelL x x.2.val < levelR E r (x.2.val+1) ∧
      levelR E r (x.2.val+1) < levelL x (x.2.val+1) := by
  rw [r_active]
  obtain ⟨c,i⟩ := x
  cases c <;> by_cases ha : E (true,i) r <;> by_cases hb : E (false,i) r <;>
    simp [gap,levelL,ha,hb] <;> omega

theorem at_left (x : Port k) (r : R) (t : ℕ) (e : t ≠ x.2.val+1) :
    levelR E r t < levelL x t := by
  have := r_range E r t
  unfold levelL
  split_ifs <;> omega

theorem at_right (x : Port k) (r : R) (t : ℕ) (e : t ≠ x.2.val) :
    levelL x t < levelR E r (t+1) := by
  have := r_range E r (t+1)
  unfold levelL
  split_ifs <;> omega

theorem represents_cross (big : 2*k ≤ N) (lt : ∀ r, lab r < N) (x : Port k) (r : R) :
    E x r ↔ Alternates (k+1) (locL N x) (locR E lab N r) := by
  constructor
  · intro h
    right
    have p := (active E x r).mp h
    intro i
    constructor
    · by_cases z : i.val = 0
      · rw [z]; exact initially E lab lt x r 0
      simp only [locR,z,↓reduceIte,raw,locL]
      apply before (lt r)
      by_cases e : i.val = x.2.val+1
      · rw [e]; exact p.2
      exact at_left E x r i.val e
    · intro _
      simp only [locR,Nat.succ_ne_zero,↓reduceIte,raw,locL]
      apply before (idL_lt big x)
      by_cases e : i.val = x.2.val
      · rw [e]; exact p.1
      exact at_right E x r i.val e
  · rintro (h|h)
    · exact (lt_asymm (h ⟨0,by omega⟩).1 (initially E lab lt x r 0)).elim
    have h1 : locL N x x.2.val < locR E lab N r (x.2.val+1) :=
      (h ⟨x.2.val,by omega⟩).2 (by dsimp; omega)
    have h2 : locR E lab N r (x.2.val+1) < locL N x (x.2.val+1) :=
      (h ⟨x.2.val+1,by omega⟩).1
    simp only [locR,Nat.succ_ne_zero,↓reduceIte,raw,locL] at h1 h2
    apply (active E x r).mpr
    constructor
    · exact (lt_or_gt_of_ne (parity E x r _ _)).resolve_right
        (fun e => lt_asymm h1 (before (lt r) e))
    exact (lt_or_gt_of_ne (parity E x r _ _).symm).resolve_right
      (fun e => lt_asymm h2 (before (idL_lt big x) e))

theorem build (hk : 2 ≤ k) (big : 2*k ≤ N)
    (lt : ∀ r, lab r < N) (inj : Function.Injective lab) :
    Word E (k+1) (bound k N) (locL N) (locR E lab N) :=
  ⟨independentL hk big, independentR E lab hk lt inj,
    fun x r => ⟨cross_apart E lab big lt x r,represents_cross E lab big lt x r⟩⟩

theorem paired [Fintype R] (hk : 2 ≤ k) : Rep E (k+1) := by
  let g := Fintype.equivFin R
  let N := Fintype.card R + 2*k
  have lt : ∀ r, (g r).val < N := fun r => by unfold N; omega
  exact ⟨_,_,_,build E (fun r => (g r).val) hk (by unfold N; omega) lt
    (fun _ _ e => g.injective (Fin.ext e))⟩

end Words6.EvenSide.Construction

namespace Words6.EvenSide

theorem upper {L R : Type} [Fintype L] [Fintype R] {k : ℕ} (hk : 2 ≤ k)
    (size : Fintype.card L = 2*k) (E : L → R → Prop) : Rep E (k+1) := by
  let f : L ≃ Port k := Fintype.equivOfCardEq (by simp [Port,size])
  obtain ⟨B,X,Y,a,b,h⟩ := Construction.paired (fun i r => E (f.symm i) r) hk
  refine ⟨B,X ∘ f,Y,⟨fun _ => a.1 _,fun _ _ n => a.2 _ _ (f.injective.ne n)⟩,b,?_⟩
  intro i r
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using h (f i) r

#print axioms Construction.build
#print axioms upper
end Words6.EvenSide
