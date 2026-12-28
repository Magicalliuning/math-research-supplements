import FlatRear
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Chord
open Shadow Border
open Lens (O)
noncomputable section

open MeasureTheory

/-- Convex combinations of the actual vertices, with no assumption
about the locations or widths of any horizontal sections. -/
def mixP (u v : P) (s : ℝ) : P := ⟨(1-s)*u.x+s*v.x,(1-s)*u.y+s*v.y⟩

inductive Body (u : ℕ → P) (n : ℕ) : P → Prop
  | vertex (i : ℕ) (h : i≤n) : Body u n (u i)
  | blend {p q : P} (w : Body u n p) (z : Body u n q)
    (s : ℝ) (lo : 0≤s) (hi : s≤1) : Body u n (mixP p q s)

/-- The horizontal section and its length. -/
def slice (u : ℕ → P) (n : ℕ) (t : ℝ) := {x : ℝ | Body u n ⟨x,t⟩}
def width (u : ℕ → P) (n : ℕ) (t : ℝ) := (volume (slice u n t)).toReal

structure Polygon (u : ℕ → P) (n : ℕ) : Prop where
  last : u n=u 0
  side : ∀ i, i<n → ∀ j, j≤n → 0 ≤ D u i (u j)
  separate : ∀ i, i<n → ∀ j, j<n → i≠j → 0 < D u i (u j)+D u i (u (j+1))

def atX (u v : P) (t : ℝ) := u.x+(t-u.y)/(v.y-u.y)*(v.x-u.x)
def hit (u v : P) (t : ℝ) : P := ⟨atX u v t,t⟩

variable {u : ℕ → P} {n i j : ℕ} {p q : P} {t l h : ℝ}

theorem mixD (u : ℕ → P) (i : ℕ) (p q : P) (s : ℝ) :
    D u i (mixP p q s)=(1-s)*D u i p+s*D u i q := by
  simp only [D,mixP,Shadow.turn];ring

theorem Polygon.bound (r : Polygon u n) (hi : i<n) (g : Body u n p) : 0 ≤ D u i p := by
  induction g with
  | vertex j hj => exact r.side i hi j hj
  | blend _ _ s lo up a b =>
    rw [mixD]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr up) a) (mul_nonneg lo b)

theorem Body.heights (g : Body u n p) :
    (∃ i, i≤n ∧ (u i).y ≤ p.y) ∧ (∃ i, i≤n ∧ p.y ≤ (u i).y) := by
  induction g with
  | vertex i hi => exact ⟨⟨i,hi,le_rfl⟩,i,hi,le_rfl⟩
  | @blend p q _ _ s lo up a b =>
    simp only [mixP]
    rcases le_total p.y q.y with h|h
    · obtain ⟨i,li,gi⟩ := a.1
      obtain ⟨j,lj,gj⟩ := b.2
      exact ⟨⟨i,li,by nlinarith⟩,j,lj,by nlinarith⟩
    · obtain ⟨i,li,gi⟩ := b.1
      obtain ⟨j,lj,gj⟩ := a.2
      exact ⟨⟨i,li,by nlinarith⟩,j,lj,by nlinarith⟩

theorem interp (g : p.y≠q.y) (t : ℝ) :
    hit p q t=mixP p q ((t-p.y)/(q.y-p.y)) := by
  have d := sub_ne_zero.mpr g.symm
  simp only [hit,atX,mixP,P.mk.injEq]
  constructor <;> field_simp <;> ring

theorem atSide (g : p.y≠q.y) (t x : ℝ) :
    Shadow.turn ⟨x,t⟩ p q=(q.y-p.y)*(atX p q t-x) := by
  have d := sub_ne_zero.mpr g.symm
  simp only [Shadow.turn,atX]
  field_simp;ring

def Up (p q : P) (l h : ℝ) := p.y≤l ∧ h≤q.y
def Down (p q : P) (l h : ℝ) := Up q p l h

theorem hitRatio (g : l<h) (z : Up p q l h ∨ Down p q l h)
    (f : t ∈ Set.Icc l h) :
    p.y≠q.y ∧ (t-p.y)/(q.y-p.y) ∈ Set.Icc (0:ℝ) 1 := by
  rcases f with ⟨x,y⟩
  rcases z with z|z <;> rcases z with ⟨a,b⟩
  · have d : 0 < q.y-p.y := by linarith
    exact ⟨by linarith,div_nonneg (by linarith) d.le,(div_le_iff₀ d).mpr (by linarith)⟩
  · have d : q.y-p.y < 0 := by linarith
    exact ⟨by linarith,div_nonneg_of_nonpos (by linarith) d.le,
      (div_le_iff_of_neg d).mpr (by linarith)⟩

theorem crossingPoint (hi : i<n) (g : l<h)
    (z : Up (u i) (u (i+1)) l h ∨ Down (u i) (u (i+1)) l h) (f : t ∈ Set.Icc l h) :
    Body u n (hit (u i) (u (i+1)) t) := by
  obtain ⟨ne,a,b⟩ := hitRatio g z f
  rw [interp ne]
  exact .blend (.vertex i hi.le) (.vertex (i+1) hi) _ a b

theorem Polygon.strip (r : Polygon u n) (hi : i<n) (hj : j<n)
    (g : l<h) (dn : Down (u i) (u (i+1)) l h) (up : Up (u j) (u (j+1)) l h)
    (f : t ∈ Set.Icc l h) :
    slice u n t=Set.Icc (atX (u i) (u (i+1)) t) (atX (u j) (u (j+1)) t) := by
  obtain ⟨a,b⟩ := dn
  obtain ⟨c,d⟩ := up
  have x : (u (i+1)).y<(u i).y := by linarith
  have y : (u j).y<(u (j+1)).y := by linarith
  let L := atX (u i) (u (i+1)) t
  let H := atX (u j) (u (j+1)) t
  have pl : Body u n ⟨L,t⟩ := crossingPoint hi g (Or.inr ⟨a,b⟩) f
  have ph : Body u n ⟨H,t⟩ := crossingPoint hj g (Or.inl ⟨c,d⟩) f
  ext w;constructor
  · intro e
    have h₁ := r.bound hi (show Body u n ⟨w,t⟩ from e)
    have h₂ := r.bound hj (show Body u n ⟨w,t⟩ from e)
    rw [D,atSide x.ne'] at h₁
    rw [D,atSide y.ne] at h₂
    exact ⟨sub_nonpos.mp (nonpos_of_mul_nonneg_right h₁ (sub_neg.mpr x)),
      sub_nonneg.mp (nonneg_of_mul_nonneg_right h₂ (sub_pos.mpr y))⟩
  rintro ⟨lo,high⟩
  change L≤w at lo
  change w≤H at high
  change Body u n ⟨w,t⟩
  rcases (lo.trans high).eq_or_lt with e|e
  · rw [show w=L by linarith];exact pl
  have z := sub_pos.mpr e
  have id : (⟨w,t⟩ : P)=mixP ⟨L,t⟩ ⟨H,t⟩ ((w-L)/(H-L)) := by
    simp only [mixP,P.mk.injEq]
    constructor <;> field_simp <;> ring
  rw [id]
  exact .blend pl ph _ (div_nonneg (sub_nonneg.mpr lo) z.le)
    ((div_le_iff₀ z).mpr (by linarith))

end
end Chord
