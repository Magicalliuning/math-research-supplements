import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Finset.Max
import Paths
import Outline

/-! Finite-coordinate bridge for the two-path test. The geometric
cover and the moment identities used as input are specified in the note. -/
namespace Shadow
noncomputable section

structure P where
  x : ℝ
  y : ℝ

structure V where
  p : P
  z : ℝ

def turn (a v b : P) : ℝ :=
  (v.x-a.x)*(b.y-a.y)-(v.y-a.y)*(b.x-a.x)

def slope (c v w : P) : ℝ :=
  (v.x-c.x)*(w.x-v.x)+(v.y-c.y)*(w.y-v.y)

def up (g v w : V) : ℝ := (v.z-g.z)*(w.z-v.z)

def score (g v w : V) : ℝ :=
  (v.p.x-g.p.x)*(w.p.x-v.p.x)+(v.p.y-g.p.y)*(w.p.y-v.p.y)+(v.z-g.z)*(w.z-v.z)

def Strict (g : V) (v : ι → V) (adj : ι → ι → Prop) (i : ι) : Prop :=
  ∀ j, adj i j → score g (v i) (v j) < 0

def Peak (c a v b : P) : Prop := slope c v a < 0 ∧ slope c v b < 0

/-- Two projected supporting sides control every other point, including
points on a side or strictly behind the visible rim. -/
theorem cone {a v b w c : P} (ht : 0 < turn a v b)
    (hl : 0 ≤ turn a v w) (hr : 0 ≤ turn v b w)
    (hne : w ≠ v) (h : Peak c a v b) : slope c v w < 0 := by
  have hx : turn a v b * (w.x-v.x) =
      turn v b w * (a.x-v.x) + turn a v w * (b.x-v.x) := by unfold turn; ring
  have hy : turn a v b * (w.y-v.y) =
      turn v b w * (a.y-v.y) + turn a v w * (b.y-v.y) := by unfold turn; ring
  have hd : 0 < turn a v w ∨ 0 < turn v b w := by
    by_contra! hh
    have l := le_antisymm hh.1 hl
    have r := le_antisymm hh.2 hr
    rw [l,r,zero_mul,zero_mul,add_zero] at hx hy
    have ex := sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left ht.ne')
    have ey := sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left ht.ne')
    apply hne
    cases w; cases v; exact congrArg₂ P.mk ex ey
  have e : turn a v b * slope c v w =
      turn v b w * slope c v a + turn a v w * slope c v b := by unfold turn slope; ring
  apply neg_of_mul_neg_right _ ht.le
  rw [e]
  rcases hd with d|d
  · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hr h.1.le)
      (mul_neg_of_pos_of_neg d h.2)
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg d h.1)
      (mul_nonpos_of_nonneg_of_nonpos hl h.2.le)

structure Rim (v : ι → V) (κ : Type) where
  i : κ → ι
  prev : κ → κ
  next : κ → κ
  different : Function.Injective i
  ccw : ∀ t, 0 < turn (v (i (prev t))).p (v (i t)).p (v (i (next t))).p
  left : ∀ t j, 0 ≤ turn (v (i (prev t))).p (v (i t)).p (v j).p
  right : ∀ t j, 0 ≤ turn (v (i t)).p (v (i (next t))).p (v j).p

variable {ι κ : Type} {v : ι → V} {adj : ι → ι → Prop}

def corner (r : Rim v κ) (g : V) (t : κ) : Prop :=
  Peak g.p (v (r.i (r.prev t))).p (v (r.i t)).p (v (r.i (r.next t))).p

def allowance (r : Rim v κ) (g : V) (adj : ι → ι → Prop) (t : κ) : Prop :=
  ∀ j, adj (r.i t) j →
    ((v j).p = (v (r.i t)).p → up g (v (r.i t)) (v j) < 0) ∧
    (0 < up g (v (r.i t)) (v j) →
     up g (v (r.i t)) (v j) < -slope g.p (v (r.i t)).p (v j).p)

/-- On a strict outline corner these are necessary and sufficient.
There is no restriction on the number of intermediate heights. -/
theorem criterion (r : Rim v κ) (g : V) (t : κ) (h : corner r g t) :
    Strict g v adj (r.i t) ↔ allowance r g adj t := by
  constructor
  · intro hs j hj
    have e := hs j hj
    change slope _ _ _ + up _ _ _ < 0 at e
    refine ⟨fun he => ?_,fun _ => by linarith⟩
    rw [he] at e
    simpa [slope] using e
  · intro hs j hj
    change slope _ _ _ + up _ _ _ < 0
    obtain ⟨h₁,h₂⟩ := hs j hj
    by_cases eq : (v j).p = (v (r.i t)).p
    · rw [eq]
      simpa [slope] using h₁ eq
    have hn := cone (r.ccw t) (r.left t j) (r.right t j) eq h
    rcases lt_or_ge 0 (up g (v (r.i t)) (v j)) with hp|hp
    · linarith only [h₂ hp]
    · exact add_neg_of_neg_of_nonpos hn hp

def escape (r : Rim v κ) (g : V) (t : κ) : Prop :=
  0 ≤ slope g.p (v (r.i t)).p (v (r.i (r.prev t))).p ∨
  0 ≤ slope g.p (v (r.i t)).p (v (r.i (r.next t))).p

/-- A single spatial maximum forces a rim blocker at one of any two
distinct labels if their height tests hold. The spatial relation is
tested only on actual adjacent labels. -/
theorem blocking (r : Rim v κ) (g : V)
    (one : ∀ i j, Strict g v adj i → Strict g v adj j → i=j)
    (safe : ∀ t, corner r g t → allowance r g adj t) (a b : κ) (hne : a ≠ b) :
    escape r g a ∨ escape r g b := by
  have cs (t : κ) (h : ¬escape r g t) : Strict g v adj (r.i t) := by
    unfold escape at h
    push Not at h
    have hp : corner r g t := h
    exact (criterion r g t hp).mpr (safe t hp)
  by_contra! h
  exact hne (r.different (one _ _ (cs a h.1) (cs b h.2)))

/-- A global extreme-height lift of each visible corner suffices.
All other vertex heights may be arbitrary within the two supports. -/
theorem extremes (r : Rim v κ) (g : V) {l h : ℝ} (lo : l < g.z) (hi : g.z < h)
    (proper : ∀ i j, adj i j → v i ≠ v j)
    (slab : ∀ j, l ≤ (v j).z ∧ (v j).z ≤ h)
    (outer : ∀ t, (v (r.i t)).z = l ∨ (v (r.i t)).z = h)
    (t : κ) : allowance r g adj t := by
  intro j hj
  have hn (eq : (v j).p = (v (r.i t)).p) : (v j).z ≠ (v (r.i t)).z := by
    intro he
    apply proper _ _ hj
    exact (show v j = v (r.i t) from by
      cases e : v j; cases f : v (r.i t); rw [e,f] at eq he
      exact congrArg₂ V.mk eq he).symm
  rcases outer t with a|a
  · have d : (v (r.i t)).z < g.z := a ▸ lo
    have b : (v (r.i t)).z ≤ (v j).z := a ▸ (slab j).1
    exact ⟨fun e => mul_neg_of_neg_of_pos (sub_neg.mpr d)
      (sub_pos.mpr (lt_of_le_of_ne b (hn e).symm)),
      fun hp => False.elim ((not_lt.mpr
       (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr d.le) (sub_nonneg.mpr b))) hp)⟩
  · have d : g.z < (v (r.i t)).z := a ▸ hi
    have b : (v j).z ≤ (v (r.i t)).z := a ▸ (slab j).2
    exact ⟨fun e => mul_neg_of_pos_of_neg (sub_pos.mpr d)
      (sub_neg.mpr (lt_of_le_of_ne b (hn e))),
      fun hp => False.elim ((not_lt.mpr
       (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr d.le) (sub_nonpos.mpr b))) hp)⟩

/-- With an injective projected fibre at each chosen rim vertex, the
actual centroid plane is also an allowed height. -/
theorem middle (r : Rim v κ) (g : V)
    (same : ∀ t, (v (r.i t)).z = g.z)
    (separate : ∀ t j, adj (r.i t) j → (v j).p ≠ (v (r.i t)).p)
    (t : κ) : allowance r g adj t := by
  intro j hj
  constructor
  · exact fun he => False.elim (separate t j hj he)
  · simp [up,same t]

/-- Pyramid specialization, allowing coincident projected tips, hidden
base vertices, and arbitrary tilts of edges. -/
theorem pyramid (r : Rim v κ) (g : V) {h : ℝ} (hp : 0 < h) (hz : 4*g.z=h)
    (proper : ∀ i j, adj i j → v i ≠ v j)
    (levels : ∀ j, (v j).z = 0 ∨ (v j).z = h)
    (one : ∀ i j, Strict g v adj i → Strict g v adj j → i=j)
    (a b : κ) (hne : a ≠ b) : escape r g a ∨ escape r g b := by
  refine blocking r g one (fun t _ => extremes r g (l:=0) (h:=h)
    (by linarith) (by linarith) proper ?_ (fun s => levels _) t) a b hne
  intro j
  rcases levels j with e|e <;> rw [e] <;> constructor <;> linarith

/-- Missing and retained samples carry the same quadrature weight at
each node. The chord inequalities use the unweighted widths. A finite
subdivision and Simpson's rule integrate these moments exactly. -/
structure Samples (k q : ℝ) where
  n : ℕ
  t : Fin n → ℝ
  D : Fin n → ℝ
  W : Fin n → ℝ
  scale : Fin n → ℝ
  pos : ∀ i, 0 < scale i
  nonD : ∀ i, 0 ≤ D i
  nonW : ∀ i, 0 ≤ W i
  sumW : 0 < ∑ i, W i
  after : ∀ i, 1 ≤ t i → D i = 0
  chordD : ∀ i j, t i < t j → t j < 1 → ((1-t i)*scale i)*D j ≤ ((1-t j)*scale j)*D i
  chordW : ∀ i j, t i < t j → t j < 1 → ((1-t j)*scale j)*W i ≤ ((1-t i)*scale i)*W j
  km : k*(∑ i, W i) = ∑ i, t i*W i
  qm : q*((∑ i, W i)+(∑ i, D i)) = (∑ i, t i*W i)+(∑ i, t i*D i)

theorem ordered {k q : ℝ} (s : Samples k q) (i j : Fin s.n) (lt : s.t i < s.t j) :
    s.D j*s.W i ≤ s.D i*s.W j := by
  rcases lt_or_ge (s.t j) 1 with h|h
  · exact (Outline.slices (a:=(1-s.t i)*s.scale i) (b:=(1-s.t j)*s.scale j)
      (mul_pos (by linarith) (s.pos i))
      (s.nonD i) (s.nonW i) (s.chordD i j lt h) (s.chordW i j lt h)).1
  · rw [s.after j h,zero_mul]
    exact mul_nonneg (s.nonD i) (s.nonW j)

theorem coordinate {k q : ℝ} (s : Samples k q) : q ≤ k := by
  let f (i j : Fin s.n) := s.D i*(s.t j*s.W j)-(s.t i*s.D i)*s.W j
  have pair (i j : Fin s.n) : 0 ≤ f i j + f j i := by
    unfold f
    rcases lt_trichotomy (s.t i) (s.t j) with h|h|h
    · linarith only [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr (ordered s i j h))]
    · rw [h]
      linarith
    · linarith only [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr (ordered s j i h))]
  have sum : 0 ≤ ∑ i, ∑ j, (f i j + f j i) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => pair i j
  simp_rw [Finset.sum_add_distrib] at sum
  have flip : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := Finset.sum_comm
  rw [flip] at sum
  have e : 0 ≤ ∑ i, ∑ j, f i j := by linarith only [sum]
  unfold f at e
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at e
  have d0 : 0 ≤ ∑ i, s.D i := Finset.sum_nonneg fun i _ => s.nonD i
  have a := s.sumW
  have z : 0 < (∑ i, s.W i)+(∑ i, s.D i) := by linarith only [a,d0]
  by_contra! hh
  linarith only [e,congrArg (fun y : ℝ => y*(∑ i, s.W i)) s.qm,
    congrArg (fun y : ℝ => y*((∑ i, s.W i)+(∑ i, s.D i))) s.km,
    mul_pos (mul_pos (sub_pos.mpr hh) z) a]

/-- Far side of a normalized unit chord, plus the retained part
inside the front triangle. Its area is a and its moment is w. -/
structure Rear (k q : ℝ) where
  n : ℕ
  A : ℝ
  h : ℝ
  M : ℝ
  fan : Outline.Prefix n A h M
  r : ℝ
  offset : 3*A*(r-1)=M
  far : 1 ≤ r
  a : ℝ
  w : ℝ
  area : 0 ≤ a
  front : w ≤ a
  km : (A+a)*k=A*r+w
  qm : 3*(1+A)*q=2+3*A*r

theorem rear {k q : ℝ} (s : Rear k q) : 3*(k-q) ≤ 1 := by
  obtain ⟨hp,_,hm,_⟩ := Outline.fan_bound s.fan
  have hkr : k ≤ s.r := by
    by_contra! h
    linarith only [s.km,s.front,mul_le_mul_of_nonneg_left s.far s.area,
      mul_lt_mul_of_pos_left h (add_pos_of_pos_of_nonneg hp s.area)]
  exact (Outline.front_bound hp hm s.offset s.qm hkr).1

/-- In affine coordinates p=0, a=(1,0), b=(0,1). The last
two equalities are the values of one affine support functional
on the base and outline centroids. -/
theorem transferred {kx ky qx qy p a b lk lq : ℝ}
    (sx : Samples kx qx) (sy : Samples ky qy) (s : Rear (kx+ky) (qx+qy))
    (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ek : lk=p+(a-p)*kx+(b-p)*ky) (eq : lq=p+(a-p)*qx+(b-p)*qy) :
    0 ≤ p+3*lk-3*lq := by
  linarith only [congrArg (fun y : ℝ => 3*y) ek,congrArg (fun y : ℝ => 3*y) eq,
    mul_nonneg ha (sub_nonneg.mpr (coordinate sx)),
    mul_nonneg hb (sub_nonneg.mpr (coordinate sy)),
    mul_nonneg hp (sub_nonneg.mpr (rear s))]

/-- The records below are evaluated on each inward affine side slack.
A pyramid triangulated over the base has threefold area moments m and
fourfold volume moments w, using correspondingly scaled masses. -/
structure ConeMoment (p k c : ℝ) where
  n : ℕ
  d : Fin n → ℝ
  f : Fin n → ℝ
  h : ℝ
  high : 0 < h
  area : 0 < ∑ i, d i
  areaM : (∑ i, d i*f i)=3*k*(∑ i, d i)
  volumeM : (∑ i, h*d i*(f i+p))=4*c*(∑ i, h*d i)

theorem coneMoment {p k c : ℝ} (s : ConeMoment p k c) : 4*c=3*k+p := by
  have a := s.volumeM
  have e (i : Fin s.n) : s.h*s.d i*(s.f i+p) = s.h*(s.d i*s.f i) + s.h*(s.d i*p) := by ring
  simp_rw [e,Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,s.areaM] at a
  apply mul_right_cancel₀ (mul_pos s.high s.area).ne'
  linarith only [a]

inductive Footprint (p k q : ℝ) : Prop
  | inside (non : 0 ≤ p) (same : k=q)
  | beyond {kx ky qx qy a b : ℝ}
    (sx : Samples kx qx) (sy : Samples ky qy) (s : Rear (kx+ky) (qx+qy))
    (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ek : k=p+(a-p)*kx+(b-p)*ky) (eq : q=p+(a-p)*qx+(b-p)*qy)

theorem pyramidSupport {p k q c : ℝ} (m : ConeMoment p k c)
    (f : Footprint p k q) : 0 ≤ 4*c-3*q := by
  rw [coneMoment m]
  cases f with
  | inside h e => linarith
  | beyond sx sy s hp ha hb ek eq =>
    linarith only [transferred sx sy s hp ha hb ek eq]

def dist2 (c v : P) := (v.x-c.x)^2+(v.y-c.y)^2

theorem far {c v w : P} (d : dist2 c w ≤ dist2 c v) (ne : v ≠ w) :
    slope c v w < 0 := by
  have h : 0 < (w.x-v.x)^2 + (w.y-v.y)^2 := by
    by_cases hx : w.x = v.x
    · have hy : w.y ≠ v.y := by
        intro e
        apply ne
        cases v; cases w
        exact congrArg₂ P.mk hx.symm e.symm
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hy))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)) (sq_nonneg _)
  unfold dist2 at d
  unfold slope
  linarith only [h,d]

def Rooted (r : Rim v κ) (g : V) : Prop :=
  ∃ a, corner r g a ∧ ∀ b, b ≠ a → escape r g b

/-- Recover the blocker hypotheses of the planar theorem. No ordering
of distances other than the actual finite maximum is input. -/
theorem rooted [Fintype κ] [Nonempty κ] (r : Rim v κ) (g : V)
    (one : ∀ i j, Strict g v adj i → Strict g v adj j → i=j)
    (safe : ∀ t, corner r g t → allowance r g adj t) : Rooted r g := by
  obtain ⟨a,_,h⟩ := Finset.exists_max_image (Finset.univ : Finset κ)
    (fun i => dist2 g.p (v (r.i i)).p) Finset.univ_nonempty
  have hp : corner r g a := by
    have cc := r.ccw a
    constructor
    · refine far (h (r.prev a) (Finset.mem_univ _)) ?_
      intro e
      rw [e] at cc
      simp [turn] at cc
    · refine far (h (r.next a) (Finset.mem_univ _)) ?_
      intro e
      rw [e] at cc
      simp [turn,mul_comm] at cc
  refine ⟨a,hp,fun b ne => ?_⟩
  exact (blocking r g one safe b a ne).resolve_right
    (fun he => he.elim (not_le.mpr hp.1) (not_le.mpr hp.2))

/-- Evaluate the scalar moment data on all inward affine slacks L.
The height is obtained by the same cone quadrature, with base z=0. -/
theorem pyramidBridge [Fintype κ] [Nonempty κ] {χ : Type}
    (r : Rim v κ) (g : V) {h : ℝ} (hp : 0 < h) (height : ConeMoment h 0 g.z)
    (proper : ∀ i j, adj i j → v i ≠ v j)
    (levels : ∀ j, (v j).z = 0 ∨ (v j).z = h)
    (one : ∀ i j, Strict g v adj i → Strict g v adj j → i=j)
    (L : χ → P → ℝ) (tip base outline : P)
    (m : ∀ i, ConeMoment (L i tip) (L i base) (L i g.p))
    (f : ∀ i, Footprint (L i tip) (L i base) (L i outline)) :
    Rooted r g ∧ ∀ i, 0 ≤ 4*L i g.p-3*L i outline := by
  have hz := coneMoment height
  refine ⟨rooted r g one (fun t _ => extremes r g (l:=0) (h:=h)
    (by linarith) (by linarith) proper ?_ (fun s => levels _) t),
    fun i => pyramidSupport (m i) (f i)⟩
  intro j
  rcases levels j with e|e <;> rw [e] <;> constructor <;> linarith

/-- F is the negative primitive of 4s³-3s². -/
def F (s : ℝ) := s^3*(1-s)

theorem simpson (x y b : ℝ) :
    b*(y-x)/6 * ((4*x^3-3*x^2) +
      4*(4*((x+y)/2)^3-3*((x+y)/2)^2)+(4*y^3-3*y^2)) =
    b*(F x-F y) := by
  unfold F
  ring

/-- On one side of the plateau, read from the far end toward the peak.
b is the first inverse slope. The next inverse slope is at least b. -/
inductive Profile : ℝ → ℝ → ℝ → Prop
  | peak (b : ℝ) : Profile 1 b 0
  | lower {y d z : ℝ} (tail : Profile y d z)
      (x b : ℝ) (hx : 0 ≤ x) (xy : x ≤ y) (hb : 0 ≤ b) (bd : b ≤ d) :
      Profile x b (b*(F x-F y)+z)

theorem profile {x b z : ℝ} (p : Profile x b z) :
    0 ≤ x ∧ x ≤ 1 ∧ b*F x ≤ z ∧ 0 ≤ z := by
  induction p with
  | peak => simp [F]
  | @lower y d z _ x b hx xy hb bd ih =>
    have fy : 0 ≤ F y :=
      mul_nonneg (pow_nonneg ih.1 3) (sub_nonneg.mpr ih.2.1)
    have fx : 0 ≤ F x :=
      mul_nonneg (pow_nonneg hx 3) (sub_nonneg.mpr (xy.trans ih.2.1))
    have hz : b*F x ≤ b*(F x-F y)+z := by
      linarith only [ih.2.2.1,mul_le_mul_of_nonneg_right bd fy]
    exact ⟨hx,xy.trans ih.2.1,hz,(mul_nonneg hb fx).trans hz⟩

/-- At a sample height the section is s Q + (1-s) p with p in Q.
The moment equation is the Simpson sum of the cubic slice moments. -/
structure SectionData (c q : ℝ) where
  n : ℕ
  w : Fin n → ℝ
  s : Fin n → ℝ
  p : Fin n → ℝ
  wt : ∀ i, 0 ≤ w i
  unit : ∀ i, s i ≤ 1
  inside : ∀ i, 0 ≤ p i
  area : 0 < ∑ i, w i*(s i)^2
  moment : c*(∑ i, w i*(s i)^2)=∑ i, w i*(s i)^2*(s i*q+(1-s i)*p i)
  x : ℝ
  y : ℝ
  b : ℝ
  d : ℝ
  a : ℝ
  e : ℝ
  left : Profile x b a
  right : Profile y d e
  length : ℝ
  plateau : 0 ≤ length
  split : (∑ i, w i*(4*(s i)^3-3*(s i)^2)) = a+e+length

theorem sectionSupport {c q : ℝ} (s : SectionData c q) (hq : 0 ≤ q) :
    0 ≤ 4*c-3*q := by
  have hn : 0 ≤ ∑ i, s.w i*(4*(s.s i)^3-3*(s.s i)^2) := by
    rw [s.split]
    exact add_nonneg (add_nonneg (profile s.left).2.2.2 (profile s.right).2.2.2) s.plateau
  have he : (4*c-3*q)*(∑ i, s.w i*(s.s i)^2) =
      (∑ i, s.w i*(4*(s.s i)^3-3*(s.s i)^2))*q +
      ∑ i, 4*s.w i*(s.s i)^2*(1-s.s i)*s.p i := by
    rw [sub_mul,mul_assoc 4,s.moment,Finset.mul_sum,Finset.mul_sum,Finset.sum_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hr : 0 ≤ ∑ i, 4*s.w i*(s.s i)^2*(1-s.s i)*s.p i := by
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (s.wt i)) (sq_nonneg _))
        (sub_nonneg.mpr (s.unit i))) (s.inside i)
  exact nonneg_of_mul_nonneg_left (he.symm ▸ add_nonneg (mul_nonneg hn hq) hr) s.area

/-- The same input interface for possibly many height levels. -/
theorem sectionBridge [Fintype κ] [Nonempty κ] {χ : Type}
    (r : Rim v κ) (g : V) {l h : ℝ} (lo : l < g.z) (hi : g.z < h)
    (proper : ∀ i j, adj i j → v i ≠ v j)
    (slab : ∀ j, l ≤ (v j).z ∧ (v j).z ≤ h)
    (outer : ∀ t, (v (r.i t)).z = l ∨ (v (r.i t)).z = h)
    (one : ∀ i j, Strict g v adj i → Strict g v adj j → i=j)
    (L : χ → P → ℝ) (outline : P) (hq : ∀ i, 0 ≤ L i outline)
    (m : ∀ i, SectionData (L i g.p) (L i outline)) :
    Rooted r g ∧ ∀ i, 0 ≤ 4*L i g.p-3*L i outline :=
  ⟨rooted r g one (fun t _ => extremes r g lo hi proper slab outer t),
    fun i => sectionSupport (m i) (hq i)⟩

/-- Different outline corners cannot both have a straight trajectory at
a change in scale slope. dx,dy describe the change in translation slope. -/
theorem kink {v w : P} {a dx dy : ℝ} (ha : a ≠ 0)
    (vx : a*v.x+dx=0) (vy : a*v.y+dy=0)
    (wx : a*w.x+dx=0) (wy : a*w.y+dy=0) : v=w := by
  have ex := mul_left_cancel₀ ha (show a*v.x=a*w.x by linarith)
  have ey := mul_left_cancel₀ ha (show a*v.y=a*w.y by linarith)
  cases v; cases w; exact congrArg₂ P.mk ex ey

/-- An abstract trace of one marked or unmarked path. Rows refer to
the audited grid corners. C may include the charge for a mark. -/
inductive Trace : ℝ → ℝ → Prop
  | initial : Trace 0 0
  | step {a b : ℝ} (path : Trace a b) {n : ℕ} (w V C G W : Fin n → ℝ)
    (cost slack budget m : ℝ) (weights : ∀ i, 0 ≤ w i)
    (old : b ≤ ∑ i, w i*V i)
    (inc : cost ≤ ∑ i, w i*C i)
    (aux : slack ≤ ∑ i, w i*G i)
    (next : (∑ i, w i*W i) ≤ budget)
    (feasible : 0 ≤ slack) (dual : 0 ≤ m)
    (audit : ∀ i, V i + C i + m*G i ≤ W i) : Trace (a+cost) budget

theorem path_bound {a b : ℝ} (d : Trace a b) : a ≤ b := by
  induction d with
  | initial => exact le_rfl
  | step path w V C G W cost slack budget m weights old inc aux next feasible dual audit ih =>
    exact Paths.propagate Finset.univ w V C G W (fun i _ => weights i)
      (ih.trans old) inc aux next feasible dual (fun i _ => audit i)

structure Join (total : ℝ) where
  n : ℕ
  w : Fin n → ℝ
  A : Fin n → ℝ
  B : Fin n → ℝ
  C : Fin n → ℝ
  x : ℝ
  y : ℝ
  z : ℝ
  a : ℝ
  b : ℝ
  limit : ℝ
  left : Trace x a
  right : Trace y b
  split : total=x+y+z
  positive : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 1
  lp : a ≤ ∑ i, w i*A i
  rp : b ≤ ∑ i, w i*B i
  close : z ≤ ∑ i, w i*C i
  rows : ∀ i, A i+B i+C i ≤ limit
  sign : limit < 0

theorem joined {total : ℝ} (s : Join total) : total < 0 := by
  rw [s.split]
  exact Paths.terminal Finset.univ s.w s.A s.B s.C
    (fun i _ => s.positive i) s.mass ((path_bound s.left).trans s.lp)
    ((path_bound s.right).trans s.rp) s.close (fun i _ => s.rows i) s.sign

/-- Take L = X minus the marked-direction coordinate, centered at
the projected volume centroid. q is L on the area centroid.
The marked support and signed area moment are exactly the variables
of the earlier two-path endpoint theorem. -/
theorem conflict {q X T Z lo hi η : ℝ} (h : 0 ≤ 4*X-3*q)
    (hT : 0 < T) (area : 3*T*q=3*T*X-Z)
    (small : lo ≤ X) (large : X ≤ hi)
    (lower : Join (Z+lo*T+η*(X-lo))) (upper : Join (Z+hi*T+η*(X-hi))) :
    False := by
  have hz : Z = -T*(3*q-3*X) := by linarith only [area]
  have bad := Paths.endpoints hT hz small large (joined lower) (joined upper)
  linarith only [h,bad]

/-- Interface to the actual planar test. There is no assumed planar
maximum count or assumed containment in this pyramid specialization.
Trace generation and the data computed from the geometry are external. -/
theorem pyramidConflict {p k q X T Z lo hi η : ℝ}
    (m : ConeMoment p k X) (f : Footprint p k q)
    (hT : 0 < T) (area : 3*T*q=3*T*X-Z)
    (small : lo ≤ X) (large : X ≤ hi)
    (lower : Join (Z+lo*T+η*(X-lo))) (upper : Join (Z+hi*T+η*(X-hi))) :
    False :=
  conflict (pyramidSupport m f) hT area small large lower upper

theorem sectionConflict {q X T Z lo hi η : ℝ}
    (m : SectionData X q) (hq : 0 ≤ q)
    (hT : 0 < T) (area : 3*T*q=3*T*X-Z)
    (small : lo ≤ X) (large : X ≤ hi)
    (lower : Join (Z+lo*T+η*(X-lo))) (upper : Join (Z+hi*T+η*(X-hi))) :
    False :=
  conflict (sectionSupport m hq) hT area small large lower upper

/-- A triangular decomposition of the base in the z=0 plane. The
coverage by these triangles is the geometric data obligation. -/
structure Fan where
  n : ℕ
  a : Fin n → P
  b : Fin n → P
  d : Fin n → P
  tip : V
  high : 0 < tip.z
  oriented : ∀ i, 0 < turn (a i) (b i) (d i)
  nonempty : Nonempty (Fin n)

def Fan.A (f : Fan) (i : Fin f.n) := turn (f.a i) (f.b i) (f.d i)
def Fan.M (f : Fan) (i : Fin f.n) :=
  let a := f.a i
  let b := f.b i
  let d := f.d i
  let p := f.tip
  (b.x-a.x)*((d.y-a.y)*(p.z-0)-0*(p.p.y-a.y)) -
  (b.y-a.y)*((d.x-a.x)*(p.z-0)-0*(p.p.x-a.x)) +
  (0:ℝ)*((d.x-a.x)*(p.p.y-a.y)-(d.y-a.y)*(p.p.x-a.x))

theorem mass (f : Fan) (i : Fin f.n) : f.M i = f.tip.z*f.A i := by
  unfold Fan.M Fan.A turn
  dsimp
  ring

theorem areas (f : Fan) : 0 < ∑ i, f.A i := by
  let _ := f.nonempty
  exact Finset.sum_pos (fun i _ => f.oriented i) Finset.univ_nonempty

theorem volumes (f : Fan) : 0 < ∑ i, f.M i := by
  simp_rw [mass, ← Finset.mul_sum]
  exact mul_pos f.high (areas f)

def Fan.xyz (f : Fan) (l : P → ℝ) (i : Fin f.n) :=
  l (f.a i) + l (f.b i) + l (f.d i)

def Fan.mean2 (f : Fan) (l : P → ℝ) :=
  (∑ i, f.A i*f.xyz l i)/(3*(∑ i, f.A i))
def Fan.mean3 (f : Fan) (l : P → ℝ) :=
  (∑ i, f.M i*(f.xyz l i+l f.tip.p))/(4*(∑ i, f.M i))

def Fan.base (f : Fan) : P := ⟨f.mean2 P.x,f.mean2 P.y⟩
def Fan.centroid (f : Fan) : V := ⟨⟨f.mean3 P.x,f.mean3 P.y⟩,
    (∑ i, f.M i*f.tip.z)/(4*(∑ i, f.M i))⟩

structure Form where
  a : ℝ
  b : ℝ
  d : ℝ

def Form.eval (l : Form) (p : P) := l.a*p.x+l.b*p.y+l.d

theorem affineArea (f : Fan) (l : Form) :
    (∑ i, f.A i*f.xyz l.eval i)=3*l.eval f.base*(∑ i, f.A i) := by
  have h (i : Fin f.n) : f.A i*f.xyz l.eval i =
     l.a*(f.A i*f.xyz P.x i)+l.b*(f.A i*f.xyz P.y i)+(3*l.d)*f.A i := by
    unfold Fan.xyz Form.eval; ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold Fan.base Form.eval Fan.mean2
  dsimp
  have hn := (areas f).ne'
  field_simp

theorem affineVolume (f : Fan) (l : Form) :
    (∑ i, f.M i*(f.xyz l.eval i+l.eval f.tip.p)) =
      4*l.eval f.centroid.p*(∑ i, f.M i) := by
  have h (i : Fin f.n) : f.M i*(f.xyz l.eval i+l.eval f.tip.p) =
    l.a*(f.M i*(f.xyz P.x i+f.tip.p.x)) + l.b*(f.M i*(f.xyz P.y i+f.tip.p.y)) +
    (4*l.d)*f.M i := by unfold Fan.xyz Form.eval; ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold Fan.centroid Form.eval Fan.mean3
  dsimp
  have hn := (volumes f).ne'
  field_simp

def Fan.directional (f : Fan) (l : Form) :
    ConeMoment (l.eval f.tip.p) (l.eval f.base) (l.eval f.centroid.p) where
  n := f.n
  d := f.A
  f := f.xyz l.eval
  h := f.tip.z
  high := f.high
  area := areas f
  areaM := affineArea f l
  volumeM := by
    have h := affineVolume f l
    simp_rw [mass] at h
    exact h

def Fan.height (f : Fan) : ConeMoment f.tip.z 0 f.centroid.z where
  n := f.n
  d := f.A
  f := fun _ => 0
  h := f.tip.z
  high := f.high
  area := areas f
  areaM := by simp
  volumeM := by
    simp only [zero_add]
    simp_rw [← mass]
    unfold Fan.centroid
    dsimp
    have hn := (volumes f).ne'
    field_simp
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The physical centre used for all comparisons is computed from
oriented tetrahedra. No prior assumption on its coordinates is needed. -/
theorem rawPyramidBridge [Fintype κ] [Nonempty κ] {χ : Type}
    (r : Rim v κ) (f : Fan)
    (proper : ∀ i j, adj i j → v i ≠ v j)
    (levels : ∀ j, (v j).z = 0 ∨ v j = f.tip)
    (one : ∀ i j, Strict f.centroid v adj i → Strict f.centroid v adj j → i=j)
    (L : χ → Form) (outline : P)
    (cut : ∀ i, Footprint ((L i).eval f.tip.p) ((L i).eval f.base) ((L i).eval outline)) :
    Rooted r f.centroid ∧
    ∀ i, 0 ≤ 4*(L i).eval f.centroid.p-3*(L i).eval outline :=
  pyramidBridge r f.centroid f.high f.height proper
    (fun j => (levels j).imp_right (congrArg V.z)) one
    (fun i => (L i).eval) f.tip.p f.base outline (fun i => f.directional (L i)) cut

/-- Scaling the height also scales the height of the physical centroid. -/
def stretch (s : ℝ) (v : V) : V := ⟨v.p,s*v.z⟩

theorem stretchScore (s : ℝ) (g v w : V) :
    score (stretch s g) (stretch s v) (stretch s w) =
    slope g.p v.p w.p + s^2*up g v w := by
  unfold stretch score slope up
  dsimp
  ring

/-- Exact squared stretch range for a corner with a singleton fibre. -/
theorem threshold (r : Rim v κ) (g : V) (t : κ) (hp : corner r g t)
    (distinct : ∀ j, adj (r.i t) j → (v j).p ≠ (v (r.i t)).p)
    (s : ℝ) :
    Strict (stretch s g) (fun i => stretch s (v i)) adj (r.i t) ↔
    ∀ j, adj (r.i t) j → 0 < up g (v (r.i t)) (v j) →
      s^2 < -slope g.p (v (r.i t)).p (v j).p / up g (v (r.i t)) (v j) := by
  constructor
  · intro hs j hj h
    have e := hs j hj
    rw [stretchScore] at e
    exact (lt_div_iff₀ h).mpr (by linarith only [e])
  · intro h j hj
    rw [stretchScore]
    rcases lt_or_ge 0 (up g (v (r.i t)) (v j)) with hu|hu
    · linarith only [(lt_div_iff₀ hu).mp (h j hj hu)]
    · exact add_neg_of_neg_of_nonpos
        (cone (r.ccw t) (r.left t j) (r.right t j) (distinct j hj) hp)
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hu)

/-- One area moment entry from the outline edge weights. The sign is
fixed by the inward test L(w) = X - x(w) in centered coordinates. -/
theorem markMoment {n : ℕ} (d x y : Fin n → ℝ) {X q : ℝ}
    (m : 3*(∑ i, d i)*q=∑ i, d i*(X+(X-x i)+(X-y i))) :
    3*(∑ i, d i)*q=3*(∑ i, d i)*X-∑ i, d i*(x i+y i) := by
  rw [m,mul_assoc,Finset.sum_mul,Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Tetrahedral input on the solid and signed area fan on the outline.
lo and hi delimit one of the support intervals in the earlier test. -/
theorem rawConflict (f : Fan) (l : Form) (q : ℝ)
    (cut : Footprint (l.eval f.tip.p) (l.eval f.base) q)
    {n : ℕ} (d x y : Fin n → ℝ) (hT : 0 < ∑ i, d i)
    {X lo hi η : ℝ} (center : l.eval f.centroid.p=X)
    (m : 3*(∑ i, d i)*q=∑ i, d i*(X+(X-x i)+(X-y i)))
    (small : lo ≤ X) (large : X ≤ hi)
    (lower : Join ((∑ i, d i*(x i+y i))+lo*(∑ i, d i)+η*(X-lo)))
    (upper : Join ((∑ i, d i*(x i+y i))+hi*(∑ i, d i)+η*(X-hi))) :
    False := by
  have support := pyramidSupport (f.directional l) cut
  rw [center] at support
  exact conflict support hT (markMoment d x y m) small large lower upper

end
end Shadow

#print axioms Shadow.cone
#print axioms Shadow.criterion
#print axioms Shadow.blocking
#print axioms Shadow.extremes
#print axioms Shadow.middle
#print axioms Shadow.pyramid
#print axioms Shadow.ordered
#print axioms Shadow.coordinate
#print axioms Shadow.rear
#print axioms Shadow.transferred
#print axioms Shadow.coneMoment
#print axioms Shadow.pyramidSupport
#print axioms Shadow.far
#print axioms Shadow.rooted
#print axioms Shadow.pyramidBridge
#print axioms Shadow.simpson
#print axioms Shadow.profile
#print axioms Shadow.sectionSupport
#print axioms Shadow.sectionBridge
#print axioms Shadow.kink
#print axioms Shadow.path_bound
#print axioms Shadow.joined
#print axioms Shadow.conflict
#print axioms Shadow.pyramidConflict
#print axioms Shadow.sectionConflict
#print axioms Shadow.mass
#print axioms Shadow.areas
#print axioms Shadow.volumes
#print axioms Shadow.affineArea
#print axioms Shadow.affineVolume
#print axioms Shadow.rawPyramidBridge
#print axioms Shadow.stretchScore
#print axioms Shadow.threshold
#print axioms Shadow.markMoment
#print axioms Shadow.rawConflict
