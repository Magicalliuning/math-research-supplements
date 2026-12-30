import NoFour
open Set
noncomputable section
namespace V13.Shell

variable {K : Set E} {g x y z : E} {n : ℕ}

def ends (K : Set E) (g x : E) (n : ℕ) : Set E := {y | Walk K g n x y}

theorem append (w : Walk K g n x y) (hz : z ∈ K) (step : canStep (y-g) (z-g)) :
    Walk K g (n+1) x z := by
  induction w with
  | nil h => exact .cons h step (.nil hz)
  | cons h q _ ih => exact .cons h q (ih step)

theorem last (w : Walk K g (n+1) x z) :
    ∃ y, Walk K g n x y ∧ z ∈ K ∧ canStep (y-g) (z-g) := by
  induction n generalizing x with
  | zero =>
    cases w with
    | cons h e tail =>
      cases tail with
      | nil hz => exact ⟨_,.nil h,hz,e⟩
  | succ n ih =>
    cases w with
    | cons h e tail =>
      obtain ⟨p,head,mem,step⟩ := ih tail
      exact ⟨p,.cons h e head,mem,step⟩

theorem endsCompact (h : IsCompact K) (hx : x ∈ K) (g : E) (n : ℕ) :
    IsCompact (ends K g x n) := by
  induction n with
  | zero =>
    have e : ends K g x 0 = {x} := by
      ext y
      constructor
      · intro w;cases w; rfl
      rintro rfl; exact Walk.nil hx
    rw [e];exact isCompact_singleton
  | succ n ih =>
    let C : Set (E × E) := {p | ‖p.2-g‖^2 ≤ inner ℝ (p.1-g) (p.2-g)}
    have cl : IsClosed C := isClosed_le (by fun_prop) (by fun_prop)
    have e : ends K g x (n+1) = Prod.snd '' ((ends K g x n ×ˢ K) ∩ C) := by
      ext z
      constructor
      · intro hz
        obtain ⟨p,w,m,s⟩ := last hz
        exact ⟨(p,z),⟨⟨w,m⟩,s⟩,rfl⟩
      rintro ⟨⟨y,z⟩,⟨⟨w,m⟩,s⟩,rfl⟩
      exact append w m s
    rw [e]
    exact ((ih.prod h).inter_right cl).image continuous_snd

theorem coveredMin (h : Body K) (hx : x ∈ K)
    (cover : K ⊆ closure (convexHull ℝ (ends K (centroid K) x 4))) :
    ∃ y, Walk K (centroid K) 4 x y ∧
      ‖x-centroid K‖^2 ≤ -3*inner ℝ (x-centroid K) (y-centroid K) := by
  let R := x-centroid K
  obtain ⟨y,mem,lo⟩ := (endsCompact h.compact hx (centroid K) 4).exists_isMinOn
    ⟨x,(Walk.nil (g:=centroid K) hx).pad (by decide)⟩
    (f:=fun z => inner ℝ R z) (by fun_prop)
  let v := fun z => inner ℝ R z
  have cv : Convex ℝ {z | v y ≤ v z} := by
    intro a ha b hb t s ht hs e
    change v y ≤ v a at ha
    change v y ≤ v b at hb
    change v y ≤ v _
    unfold v at *
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    linarith only [mul_le_mul_of_nonneg_left ha ht,mul_le_mul_of_nonneg_left hb hs,
      congrArg (fun k : ℝ => k*inner ℝ R y) e]
  have sub : K ⊆ {z | v y ≤ v z} :=
    cover.trans (closure_minimal (convexHull_min (fun z hz => lo hz) cv)
      (isClosed_le continuous_const (by unfold v;fun_prop)))
  have all (z) (hz : z ∈ K) : 0 ≤ aff (-inner ℝ R y) R z :=
    by have q : inner ℝ R y ≤ inner ℝ R z := sub hz; unfold aff; linarith
  have q := onePoint h all hx
  refine ⟨y,mem,?_⟩
  change ‖R‖^2 ≤ -3*inner ℝ R (y-centroid K)
  rw [← real_inner_self_eq_norm_sq,inner_sub_right R y (centroid K)]
  have a : inner ℝ R R = inner ℝ R x-inner ℝ R (centroid K) :=
    inner_sub_right _ _ _
  unfold aff at q
  linarith

end V13.Shell
