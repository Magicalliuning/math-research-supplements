import TiltLine
import Wave456
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Tilt
open Wave.Witness Wave.Edge Wave.Short
noncomputable section

theorem finite_sep {p : ℕ} {r T : ℝ} (h : pairAt p r) :
    (∃ P, IsProjection p P ∧ Ends Sep P T) ↔ r≤T := by
  constructor
  · rintro ⟨P,hp,he⟩
    apply (he _ (at_positive h).le).mp
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact sep4_endpoint P hp.1 hp.2.1 hp.2.2
    · exact sep5_endpoint P hp.1 hp.2.1 hp.2.2
    · exact sep6_endpoint P hp.1 hp.2.1 hp.2.2
  intro ht
  obtain ⟨P,hp,A,_⟩ := (both_iff h).mpr ht
  exact ⟨P,hp,A⟩

theorem finite_ppt {p : ℕ} {r T : ℝ} (h : pairAt p r) :
    (∃ P, IsProjection p P ∧ Ends PPT P T) ↔ r≤T := by
  constructor
  · rintro ⟨_,hp,he⟩
    exact allowed h hp he
  intro ht
  obtain ⟨P,hp,_,B⟩ := (both_iff h).mpr ht
  exact ⟨P,hp,B⟩

theorem canonical_sep (p : ℕ) : Sep (canonical p) := by
  let w : Idx → ℝ := fun i => if 3*i.1.val+i.2.val < p then 1 else 0
  have h : canonical p = ∑ i : Idx, w i • cell i.1 i.2 1 := by
    ext i j
    simp only [canonical,Matrix.sum_apply,Matrix.smul_apply,cell,Matrix.single_apply,
      Prod.mk.eta,Complex.real_smul,Complex.ofReal_one,ite_and,mul_ite,mul_one,mul_zero]
    by_cases e : i=j
    · subst j; simp [w,apply_ite Complex.ofReal]
    · simp [e]
  rw [h]
  refine Cube.sep_sum _ _ (fun i _ => Sep.scale ?_ (one_cell _ _ (by norm_num)).separable)
  unfold w
  split <;> norm_num

theorem never_stops {p : ℕ} {r : ℝ} (h : pairAt p r) :
    ∃ P, IsProjection p P ∧ ∀ s : ℝ, 0≤s → Sep (1+s • P) ∧ PPT (1+s • P) := by
  have hp : p=4 ∨ p=5 ∨ p=6 := by
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  refine ⟨_,canonical_projection hp,?_⟩
  intro s hs
  have a := Sep.add sep_one (Sep.scale hs (canonical_sep p))
  exact ⟨a,sep_ppt a⟩

end
end Wave.Tilt
set_option pp.fullNames true
#print Wave.Tilt.Ends
#check Wave.Tilt.realise
#check Wave.Tilt.both_iff
#check Wave.Tilt.never_stops
#print axioms Wave.Tilt.realise
#print axioms Wave.Tilt.both_iff
#print axioms Wave.Tilt.finite_sep
#print axioms Wave.Tilt.finite_ppt
#print axioms Wave.Tilt.never_stops

