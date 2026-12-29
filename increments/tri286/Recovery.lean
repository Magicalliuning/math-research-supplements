import Prefix

/-! Information-retention test. Fix column -5 and desired value 6.
Know every smaller column hit, the current four blocker bits and row mod 4.
Even on the actual orbit this does not determine the next column entry. -/
namespace Tri286.Gate
open OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1.Diag

def snapshot (R : ℕ → ℕ → ℕ) (x : ℕ) : Prop :=
  (x+5)%4=0 ∧
  (∀ v < 6, ∃ i < x, R v i=i+5) ∧
  (∀ i < x, R 6 i ≠ i+5) ∧
  R 6 x < x+5 ∧
  (∀ i < x, R 6 i ≠ x+5) ∧
  (∀ i < x, 2*R 6 i ≠ x+10+i)

instance (R : ℕ → ℕ → ℕ) (x : ℕ) : Decidable (snapshot R x) := by
  unfold snapshot
  infer_instance

lemma snapshot_actual (R : ℕ → ℕ → ℕ) (hr : ∀ v i, i ≤ 2*R v i ∧ a (R v i*R v i+i)=v)
    (x : ℕ) (hx : x < 13) (h : snapshot sample x) : snapshot R x := by
  have e := correct sample_ok R hr
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆⟩ := h
  refine ⟨e₁,?_,?_,?_,?_,?_⟩
  · intro v hv
    obtain ⟨i,hi,he⟩ := e₂ v hv
    exact ⟨i,hi,(e v (by omega) i (by omega)).trans he⟩
  · intro i hi
    rw [e 6 (by decide) i (by omega)]
    exact e₃ i hi
  · rw [e 6 (by decide) x hx]
    exact e₄
  · intro i hi
    rw [e 6 (by decide) i (by omega)]
    exact e₅ i hi
  intro i hi
  rw [e 6 (by decide) i (by omega)]
  exact e₆ i hi

lemma at_sample (R : ℕ → ℕ → ℕ) (hr : ∀ v i, i ≤ 2*R v i ∧ a (R v i*R v i+i)=v)
    (x v : ℕ) (hx : x < 13) (hv : v < 17) (he : sample v x=x+5) :
    V (x+5) (-5) = v := by
  have e := (correct sample_ok R hr v hv x hx).trans he
  have a := (hr v x).2
  rw [e] at a
  have b := (label_eq (-5) (x+5) (by rw [abs_le];omega)).2.2
  rw [show (((x+5:ℕ):ℤ)+ -5).toNat=x by omega] at b
  exact b.trans a

theorem two_histories (R : ℕ → ℕ → ℕ) (hr : ∀ v i, i ≤ 2*R v i ∧ a (R v i*R v i+i)=v) :
    snapshot R 7 ∧ snapshot R 11 ∧
    R 6 7=4 ∧ R 6 11=9 ∧ V 13 (-5)=16 ∧ V 17 (-5)=6 := by
  have e := correct sample_ok R hr
  exact ⟨snapshot_actual R hr 7 (by decide) (by decide +kernel),
    snapshot_actual R hr 11 (by decide) (by decide +kernel),
    (e 6 (by decide) 7 (by decide)).trans (by decide +kernel),
    (e 6 (by decide) 11 (by decide)).trans (by decide +kernel),
    at_sample R hr 8 16 (by decide) (by decide) (by decide +kernel),
    at_sample R hr 12 6 (by decide) (by decide) (by decide +kernel)⟩

/-- A decoder of the next hit would have to give the same answer on this
fiber. The two certified prefixes force opposite answers. -/
theorem no_prediction :
    ∃ R : ℕ → ℕ → ℕ, (∀ v i, i ≤ 2*R v i ∧ a (R v i*R v i+i)=v) ∧
      ¬ ∃ b : Bool, ∀ x, snapshot R x → (V (x+6) (-5)=6 ↔ b=true) := by
  choose R h using fun v i => actual_left_rays i v
  obtain ⟨a,b,_,_,h₁,h₂⟩ := two_histories R h
  refine ⟨R,h,?_⟩
  rintro ⟨t,ht⟩
  have : V 13 (-5)=6 := (ht 7 a).mpr ((ht 11 b).mp h₂)
  omega

end Tri286.Gate
