import Span
namespace Lens
open Mesh Real Remainder
noncomputable section

theorem tangent (j : ℕ) {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    x^j*((j+1:ℝ)*z-j*x) ≤ z^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have d : 0 ≤ (z-x)*(z^(j+1)-x^(j+1)) := by
      rcases le_total x z with h|h
      · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ hx h _))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
          (sub_nonpos.mpr (pow_le_pow_left₀ hz h _))
    push_cast
    rw [pow_succ z (j+1),pow_succ x j]
    rw [pow_succ x j] at d
    linarith only [d,mul_le_mul_of_nonneg_left ih hx]

theorem cosMix {x y t : ℝ} (u : x ∈ Set.Icc 0 (π/2))
    (v : y ∈ Set.Icc 0 (π/2)) (ht : t ∈ U) :
    mix t (cos x) (cos y) ≤ cos (mix t x y) := by
  let f := fun z : ℝ => x+(y-x)*z
  have h (z : ℝ) : HasDerivAt f (y-x) z := by
    convert (((hasDerivAt_id' z).const_mul (y-x)).const_add x) using 1 <;> first | rfl | ring
  have l : ∀ z, HasDerivAt (fun r => -cos (f r)) (sin (f z)*(y-x)) z := by
    intro z
    convert (h z).cos.neg using 1 <;> first | rfl | ring
  have d := secant l (fun z => (h z).sin.mul_const (y-x)) (t:=t) (by
    intro z hz
    have e : 0 ≤ cos (f z) := by
      have k : f z = mix z x y := by unfold f mix;ring
      apply cos_nonneg_of_mem_Icc
      rw [k]
      refine ⟨?_,mix_mono hz u.2 v.2⟩
      have b := mix_le hz u.1 v.1
      unfold mix at *
      linarith only [pi_pos,b]
    rw [mul_assoc]
    exact mul_nonneg e (mul_self_nonneg _)) ht
  have a : f 0=x := by simp [f]
  have b : f 1=y := by simp [f]
  have c : f t=mix t x y := by unfold f mix; ring
  rw [a,b,c] at d
  unfold mix at *
  linarith only [d]

theorem amplitudeStep (j : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hu : a ≤ (j:ℝ)*(π/2))
    (lo : a ≤ b) (hi : b-a ≤ π/2) :
    A j a*cos (b-a) ≤ A (j+1) b := by
  by_cases z : j=0
  · subst j
    have x : a=0 := by simp at hu; linarith
    simp [A,x]
  have p : (0:ℝ) < j := by positivity
  have m : 0 < (j:ℝ)+1 := by positivity
  have ea : a/j ∈ Set.Icc (0:ℝ) (π/2) := argHalf ha hu
  have eb : b-a ∈ Set.Icc (0:ℝ) (π/2) := ⟨sub_nonneg.mpr lo,hi⟩
  have ht : 1/((j:ℝ)+1) ∈ U :=
    ⟨by positivity,(div_le_iff₀ m).mpr (by linarith)⟩
  have q := cosMix ea eb ht
  rw [show mix (1/((j:ℝ)+1)) (a/j) (b-a) = b/(j+1:ℝ) by unfold mix; field_simp;ring] at q
  have x : 0 ≤ cos (a/j) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos,ea.1],ea.2⟩
  have y : 0 ≤ cos (b/((j:ℝ)+1)) := cos_nonneg_of_mem_Icc
    ⟨by linarith [pi_pos,show 0 ≤ b/((j:ℝ)+1) from div_nonneg (ha.trans lo) m.le],
     (div_le_iff₀ m).mpr (by linarith only [hu,hi])⟩
  have k : cos (b-a) ≤ ((j:ℝ)+1)*cos (b/((j:ℝ)+1))-j*cos (a/j) := by
    unfold mix at q
    field_simp at q
    linarith only [q]
  unfold A
  push_cast
  exact (mul_le_mul_of_nonneg_left k (pow_nonneg x j)).trans (tangent j x y)

def proj (z : ℤ) (a r : ℝ) := r*direction (tiltR z) a 0
def cross (a b r s : ℝ) (c : Bool) := r*s*sine c a b

/-- Physical polar input independent of the mesh and of all dual prices. -/
inductive Route (z : ℤ) (X : ℝ) : ℕ → ℝ → ℝ → Bool → ℝ → ℝ → Prop
  | root : Route z X 0 0 1 false 0 0
  | step {j : ℕ} {a r T Z : ℝ} (b s : ℝ) (m : Move)
      (old : Route z X j a r m.src T Z)
      (lo : a ≤ b) (hi : b-a < π/2) (nn : 0 ≤ s)
      (arrow : s ≤ r*cos (b-a))
      (orientation : 0 ≤ r*s*sin (b-a)+r*sin a-s*sin b)
      (hit : m = .take → X = proj z b s) :
      Route z X (j+1) b s m.dst (T+cross a b r s false)
        (Z+cross a b r s false*(proj z a r+proj z b s))

variable {h R j : ℕ} {z : ℤ} {X a r T Z : ℝ} {f : Bool}
theorem Route.bounds (q : Route z X j a r f T Z) :
    0 ≤ a ∧ (a < (j:ℝ)*(π/2) ∨ j=0 ∧ a=0) ∧ 0 ≤ r ∧ r ≤ A j a := by
  induction q with
  | root => simp [A]
  | @step j x u _ _ b s m old lo hi nn arrow orientation hit ih =>
    have h' : x ≤ (j:ℝ)*(π/2) := ih.2.1.elim (fun e => e.le)
      (fun e => e.2.le.trans (by positivity))
    have c := cos_nonneg_of_mem_Icc (x:=b-x) ⟨by linarith [pi_pos],hi.le⟩
    refine ⟨ih.1.trans lo,Or.inl ?_,nn,arrow.trans ((mul_le_mul_of_nonneg_right ih.2.2.2 c).trans
      (amplitudeStep j ih.1 h' lo hi.le))⟩
    push_cast
    linarith

theorem Route.locate (q : Route z X j a r f T Z)
    (p : 0<h) (pr : 0<R) (lim : a < 2*π) :
    ∃ s : Place h R j, angle s = a ∧ length s = r := by
  obtain ⟨ha,hj,nr,ra⟩ := q.bounds
  have ps := stepPos p
  have hi : a/Lens.step h < top h j ∨ j=0 ∧ a/Lens.step h=0 := by
    rcases hj with lt|e
    · left
      unfold top
      rw [Nat.cast_min,lt_min_iff]
      push_cast
      constructor
      · rw [div_lt_iff₀ ps,turn p]
        exact lim
      · rw [div_lt_iff₀ ps,mul_assoc,halfTurn p]
        exact lt
    · exact Or.inr ⟨e.1,by rw [e.2,zero_div]⟩
  have rr : ∃ u : ℝ, u ∈ U ∧ A j a*u=r := by
    rcases (nr.trans ra).eq_or_lt with h0|h0
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith only [nr,ra,h0]⟩
    · exact ⟨r/A j a,⟨div_nonneg nr h0.le,(div_le_iff₀ h0).mpr (by linarith only [ra])⟩,
        mul_div_cancel₀ r h0.ne'⟩
  obtain ⟨u,hu,eq⟩ := rr
  obtain ⟨s,hs,hv⟩ := Place.cover pr _ _ (div_nonneg ha ps.le) hi hu
  have e : angle s=a := by unfold angle; rw [hs,div_mul_cancel₀ _ ps.ne']
  exact ⟨s,e,by unfold length;rw [e,hv,eq]⟩

def rootPlace (h R : ℕ) (p : 0<R) : Place h R 0 :=
  ⟨0,le_rfl,Or.inr ⟨rfl,rfl⟩,⟨R-1,by omega,1,⟨zero_le_one,le_rfl⟩⟩⟩

theorem rootLast (p : 0<R) (h : ℕ) : (rootPlace h R p).c.ix true = R := by
  simp [rootPlace,Cell.ix]
  omega

theorem rootLength (p : 0<R) (h : ℕ) : length (rootPlace h R p)=1 := by
  unfold length Cell.val avg
  simp only [rootLast]
  have w : rad R R=1 := by
    unfold rad node
    push_cast
    rw [sub_self,zero_pow (by decide : 2≠0),sub_zero,div_self (spos p).ne']
  simp [rootPlace,A,mix,w]

theorem meshStep {b : ℝ} (p : 0<h) (s : Place h R j) (t : Place h R (j+1))
    (xs : angle s=a) (xt : angle t=b) (lo : a ≤ b) (hi : b-a < π/2) :
    s.a ≤ t.a ∧ t.a ≤ s.a+h := by
  unfold angle at xs xt
  have q := halfTurn p
  constructor <;> apply le_of_mul_le_mul_right _ (stepPos p) <;> linarith only [xs,xt,lo,hi,q]

end
end Lens
