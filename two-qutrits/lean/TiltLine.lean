import TiltProducts
import TiltProbe
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Tilt
open Wave.Witness Wave.Edge Wave.Short
noncomputable section

def Ends (C : Op → Prop) (P : Op) (T : ℝ) :=
  ∀ s : ℝ, 0≤s → (C (1+s • P) ↔ s≤T)

theorem convex_line {T s : ℝ} {P : Op} (h : Sep (1+T • P))
    (ht : 0<T) (hs : 0≤s) (hu : s≤T) : Sep (1+s • P) := by
  have ha := div_nonneg hs ht.le
  have hb : 0 ≤ 1-s/T := sub_nonneg.mpr ((div_le_one ht).mpr hu)
  have e : 1 + s • P = (1-s/T) • (1:Op) + (s/T) • (1+T • P) := by
    rw [sub_smul,one_smul,smul_add,smul_smul,div_mul_cancel₀ _ ht.ne']
    abel
  rw [e]
  exact Sep.add (Sep.scale hb sep_one) (Sep.scale ha h)

theorem necessity {p : ℕ} {T u v s : ℝ} (h : Layout p T u v)
    (hp : PPT (1+s • plane p u v)) : s≤T := by
  have e := (Complex.nonneg_iff.mp (hp.2.dotProduct_mulVec_nonneg (vector p T v))).1
  rw [← trace_form,trace_mul_comm,← pt_bilinear] at e
  change 0 ≤ (witness p T v * (1+s • plane p u v)).trace.re at e
  rw [response h] at e
  exact (div_le_one h.pos).mp (sub_nonneg.mp e)

theorem simultaneous {p : ℕ} {T u v : ℝ} (h : Layout p T u v) :
    Ends Sep (plane p u v) T ∧ Ends PPT (plane p u v) T := by
  have he := (at_stop h).separable
  exact ⟨fun _ hs => ⟨fun a => necessity h (sep_ppt a),convex_line he h.pos hs⟩,
         fun _ hs => ⟨necessity h,fun hu => sep_ppt (convex_line he h.pos hs hu)⟩⟩

/-- Every finite individual cutoff above the absolute one is attainable,
    simultaneously for separability and PPT, with a fixed pure PT witness. -/
theorem realise {p : ℕ} {r T : ℝ} (h : pairAt p r) (ht : r≤T) :
    ∃ (P : Op) (w : Vec), IsProjection p P ∧ Ends Sep P T ∧ Ends PPT P T ∧
      Pieces (count p) (rayState p T P) ∧ star w ⬝ᵥ w=1 ∧
      ∀ s : ℝ, (rowPT (ket w)*rayState p s P).trace.re = (1-s/T)/(9+(p:ℝ)*s) := by
  obtain ⟨u,v,g⟩ := make_layout h ht
  exact ⟨plane p u v, vector p T v, projection g,(simultaneous g).1,(simultaneous g).2,
      at_density g,unit g,ray_response g⟩

theorem allowed {p : ℕ} {r T : ℝ} (h : pairAt p r)
    {P : Op} (hp : IsProjection p P) (he : Ends PPT P T) : r≤T := by
  have hr := (at_positive h).le
  apply (he r hr).mp
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ppt4 hr le_rfl P hp.1 hp.2.1 hp.2.2
  · exact ppt5 hr le_rfl P hp.1 hp.2.1 hp.2.2
  · exact ppt6 hr le_rfl P hp.1 hp.2.1 hp.2.2

theorem both_iff {p : ℕ} {r T : ℝ} (h : pairAt p r) :
    (∃ P, IsProjection p P ∧ Ends Sep P T ∧ Ends PPT P T) ↔ r≤T := by
  constructor
  · rintro ⟨_,hp,_,he⟩
    exact allowed h hp he
  intro ht
  obtain ⟨P,_,hp,A,B,_⟩ := realise h ht
  exact ⟨P,hp,A,B⟩

end
end Wave.Tilt
#print axioms Wave.Tilt.simultaneous
#print axioms Wave.Tilt.realise
#print axioms Wave.Tilt.both_iff

