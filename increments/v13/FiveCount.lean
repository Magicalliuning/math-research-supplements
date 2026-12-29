import Frame
import SignAudit
noncomputable section
namespace V13.Orbit
variable {ι : Type} [Fintype ι] {v : ι → E} {p : ι → ι} {r : ι}

omit [Fintype ι] in
theorem stressSigned (ok : stress v r p) : signedTest v r p := by
  obtain ⟨s,q,_,mem,all⟩ := ok
  intro u ne
  by_contra! none
  have pos := mul_self_pos.mpr ne
  conv_rhs at pos =>
    rhs
    rw [all u]
  rw [Finset.mul_sum] at pos
  apply pos.not_ge
  apply Finset.sum_nonpos
  intro i hi
  rw [mul_left_comm]
  exact mul_nonpos_of_nonneg_of_nonpos (mem i hi).2 (none _ (mem i hi).1)

def weighted (v : ι → E) (r : ι) (p : ι → ι) :=
  Shape v ∧ (∀ i, i ≠ r → p i ≠ i ∧ 0 ≤ slack v p i) ∧ stress v r p

theorem useWeighted (h : weighted v r p) : works v r p :=
  fun i n => ⟨(h.2.1 i n).1,(arrow_iff h.1 _ _).mpr (h.2.1 i n).2⟩

theorem fixedFive (r : ι) (p : ι → ι) :
    (∃ v : ι → E, Shape v ∧ works v r p) ↔ ∃ v : ι → E, weighted v r p := by
  constructor
  · rintro ⟨v,h,w⟩
    obtain ⟨L,H,W,m⟩ := optimize h w
    exact ⟨_,H,fun i n => ⟨(W i n).1,(arrow_iff H _ _).mp (W i n).2⟩,five H W m⟩
  · exact fun ⟨v,h⟩ => ⟨v,h.1,useWeighted h⟩

theorem countFive (n : ℕ) :
    attainable n ↔ ∃ (v : Fin n → E) (r : Fin n) (p : Fin n → Fin n), weighted v r p := by
  constructor
  · intro a
    obtain ⟨v,r,p,h⟩ := (exactCount n).mp a
    obtain ⟨u,b⟩ := (fixedFive r p).mp ⟨v,h.1,restore h⟩
    exact ⟨u,r,p,b⟩
  · rintro ⟨v,r,p,h⟩
    exact (signedCount n).mpr ⟨v,r,p,h.1,h.2.1,stressSigned h.2.2⟩

theorem pathsFive (k : Fin 7) :
    (∃ v : Fin 13 → E, Shape v ∧ works v (pathRoot k) (toward k)) ↔
    ∃ v : Fin 13 → E, weighted v (pathRoot k) (toward k) ∧
      wide (hull v) (v (pathRoot k)) (sectionRatio k) := by
  rw [fixedFive]
  exact ⟨by rintro ⟨v,h⟩;exact ⟨v,h,(pathSection h.1 k (useWeighted h)).2⟩,
    fun ⟨v,h,_⟩ => ⟨v,h⟩⟩

end V13.Orbit

#check V13.Orbit.countFive
#check V13.Orbit.pathsFive
#print V13.Orbit.weighted
#print V13.Orbit.stress
#print axioms V13.Halfspace.sparse
#print axioms V13.Orbit.five
#print axioms V13.Orbit.stressSigned
#print axioms V13.Orbit.fixedFive
#print axioms V13.Orbit.countFive
#print axioms V13.Orbit.pathsFive
