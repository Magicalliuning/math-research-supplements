import ShortCheck

/-! A local state consists of one chart of a full-dimensional solid,
the root and mark positions, and necessary support inequalities. -/
open V13.Shell Set
noncomputable section
namespace V13.ShortFan

structure State (F : Axes) (x y : ℝ) where
  K : Set E
  full : Body K
  chart : Chart K
  root : chart.atPoint 1000 0
  inside : ∀ a b : ℤ, reaches (x/S) (y/S) ((a:ℝ)/1000) ((b:ℝ)/1000) → chart.atPoint a b
  near : ∀ l : Plane, safe F 2 l S 0 → 0 ≤ (l.1:ℝ)*S + l.2.1*x + l.2.2*y
  both : ∀ l : Plane, safe F 2 l S 0 → safe F 3 l x y →
    (∀ z ∈ K, 0 ≤ value l (chart.x z) (chart.y z)) ∧
    (l.2.1:ℝ) ≤ 3*l.1 ∧ (l.2.1:ℝ)*x+l.2.2*y ≤ 3*l.1*(S:ℝ)

def closed (T : Rect) :=
  ∀ (F : Axes) (x y : ℝ), T.has x y → State F x y → False

def outside (T : Rect) (l : Plane) (t : RatPair) :=
  testR l t && T.check (fun x y => decide (0 ≤ (-l.1*S-1) + (-l.2.1)*x + (-l.2.2)*y))

def over (T : Rect) (l : Plane) (d : Cert) :=
  test T l d && (decide (3*l.1 < l.2.1) ||
      T.check (fun x y => decide (0 ≤ (-(3*l.1*S)-1)+l.2.1*x+l.2.2*y)))

def inspect (T : Rect) : List Plane → List Cert → Bool
  | [],[] => true
  | [l],[] => decide (l = (1,0,0))
  | l::L,d::D => test T l d && inspect T L D
  | _,_ => false

variable {T : Rect} {l : Plane} {t : RatPair} {d : Cert}
  {x y : ℝ} {L : List Plane} {cs : List Cert} {F : Axes}

theorem byDistance (h : outside T l t = true) : closed T := by
  intro F x y ok model
  rw [outside,Bool.and_eq_true] at h
  have a := model.near l (ofRoot F h.1)
  have b := integerTest ok h.2
  push_cast at b
  linarith only [a,b]

theorem bySupport (h : over T l d = true) : closed T := by
  intro F x y ok model
  rw [over,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨a,b⟩ := both F ok h.1
  obtain ⟨_,r,m⟩ := model.both l a b
  rcases h.2 with bad|test'
  · have e : 3*(l.1:ℝ) < l.2.1 := by exact_mod_cast bad
    exact r.not_gt e
  have v := integerTest ok test'
  push_cast at v
  linarith only [v,m]

theorem supported (ok : T.has x y) (model : State F x y) (h : inspect T L cs = true) :
    model.chart.supports L := by
  induction L generalizing cs with
  | nil => exact fun _ _ _ h => (List.not_mem_nil h).elim
  | cons l L ih =>
    cases cs with
    | nil =>
      cases L with
      | nil =>
        simp only [inspect,decide_eq_true_eq] at h
        subst l
        intro z _ p hp
        rw [List.mem_singleton] at hp
        subst p
        norm_num [value]
      | cons => simp [inspect] at h
    | cons d ds =>
      rw [inspect,Bool.and_eq_true] at h
      obtain ⟨a,b⟩ := both F ok h.1
      intro z hz p hp
      rcases List.mem_cons.mp hp with rfl|mem
      · exact (model.both p a b).1 z hz
      exact ih h.2 z hz p mem

theorem byIntegral {a b : ℤ} (h : inspect T L cs = true) (m : hitTest T a b = true)
    (bad : ∀ {K : Set E}, Body K → ∀ {C : Chart K}, C.supports L →
      C.atPoint 1000 0 → C.atPoint a b → False) : closed T := by
  intro F x y ok model
  exact bad model.full (supported ok model h) model.root (model.inside _ _ (included ok m))

theorem cutX {a b c d e : ℤ} (left : closed ⟨a,e,c,d⟩)
    (right : closed ⟨e,b,c,d⟩) : closed ⟨a,b,c,d⟩ := by
  intro F x y h st
  rcases le_total x (e:ℝ) with p|p
  · exact left F x y ⟨h.1,p,h.2.2⟩ st
  exact right F x y ⟨p,h.2⟩ st

theorem cutY {a b c d e : ℤ} (left : closed ⟨a,b,c,e⟩)
    (right : closed ⟨a,b,e,d⟩) : closed ⟨a,b,c,d⟩ := by
  intro F x y h st
  rcases le_total y (e:ℝ) with p|p
  · exact left F x y ⟨h.1,h.2.1,h.2.2.1,p⟩ st
  exact right F x y ⟨h.1,h.2.1,p,h.2.2.2⟩ st

end V13.ShortFan
#print axioms V13.ShortFan.byDistance
#print axioms V13.ShortFan.bySupport
#print axioms V13.ShortFan.byIntegral
#print axioms V13.ShortFan.cutX
#print axioms V13.ShortFan.cutY
