import NoDivision

namespace Chord
open Shadow Border
open Lens (O)
noncomputable section

def embed (p A B v : P) := chart p A B v.x v.y
def lift (p A B : P) (u : ℕ → P) := fun i => embed p A B (u i)

theorem scaled (p A B u v w : P) :
    Shadow.turn (embed p A B u) (embed p A B v) (embed p A B w) =
      Shadow.turn p A B*Shadow.turn u v w := by
  simp only [Shadow.turn,embed,chart];ring

theorem value (F : Form) (p A B v : P) :
    F.eval (embed p A B v)=F.eval p+(F.eval A-F.eval p)*v.x+(F.eval B-F.eval p)*v.y :=
  onChart F p A B v.x v.y

def centre (p A B : P) (u : ℕ → P) (n : ℕ) :=
  chart p A B (mean u n P.x) (mean u n P.y)

variable {p A B : P} {u : ℕ → P} {n m k : ℕ}

theorem areaScale (p A B : P) (u : ℕ → P) (n : ℕ) :
    area (lift p A B u) n (embed p A B a) = Shadow.turn p A B*area u n a := by
  unfold area D lift
  simp_rw [scaled,Finset.mul_sum]

theorem lifted (p A B : P) (u : ℕ → P) (n : ℕ) (F : Form) (H : ℝ) :
    (∑ i ∈ Finset.range n, Border.residual F H (embed p A B a)
      (lift p A B u i) (lift p A B u (i+1))) =
    Shadow.turn p A B*((3*F.eval p-3*H)*area u n a+
      (F.eval A-F.eval p)*mass u n a P.x+(F.eval B-F.eval p)*mass u n a P.y) := by
  unfold area mass
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold lift Border.residual D
  rw [scaled,value,value,value]
  ring

theorem identify (det : 0 < Shadow.turn p A B) (pos : 0 < area u n a)
    {x : P} (e : ∀ F : Form, (∑ i ∈ Finset.range n, Border.residual F (F.eval x)
      (embed p A B a) (lift p A B u i) (lift p A B u (i+1)))=0) :
    x=centre p A B u n := by
  have test (F : Form) : F.eval x=F.eval (centre p A B u n) := by
    have g := e F
    rw [lifted] at g
    have h := (mul_eq_zero.mp g).resolve_left det.ne'
    rw [← eqMean pos P.x,← eqMean pos P.y] at h
    unfold centre
    rw [onChart]
    apply mul_left_cancel₀ pos.ne'
    linarith only [h]
  have ex : x.x=(centre p A B u n).x := by simpa [Form.eval] using test ⟨1,0,0⟩
  have ey : x.y=(centre p A B u n).y := by simpa [Form.eval] using test ⟨0,1,0⟩
  cases x;exact congrArg₂ P.mk ex ey

/-- A base vertex list and its physical tetrahedral coordinates.
Only coordinates are checked. -/
structure Base (w : ℕ → P) (n : ℕ) (f : Fan) : Prop where
  length : n=f.n+2
  first : ∀ i, f.a i=w 0
  second : ∀ i, f.b i=w (i.val+1)
  third : ∀ i, f.d i=w (i.val+2)

variable {w : ℕ → P} {f : Fan}

theorem Base.interior (h : Base w n f) (last : w n=w 0) (g : P → P → ℝ)
    (zero : ∀ x, g (w 0) x=0) (final : ∀ x, g x (w 0)=0) :
    (∑ i ∈ Finset.range n, g (w i) (w (i+1)))=∑ i, g (f.b i) (f.d i) := by
  rw [h.length, Finset.sum_range_succ,Finset.sum_range_succ',zero]
  rw [h.length] at last
  rw [last,final,add_zero,add_zero,Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [h.second,h.third]

theorem Base.positive (h : Base w n f) (last : w n=w 0) :
    0 < area w n (w 0) := by
  unfold area D
  rw [h.interior last (Shadow.turn (w 0)) (by intro x;simp [Shadow.turn])
    (by intro x;simp [Shadow.turn])]
  have gg := areas f
  simp only [Fan.A,h.first] at gg
  exact gg

theorem Base.residual (h : Base w n f) (last : w n=w 0) (F : Form) :
    (∑ i ∈ Finset.range n, Border.residual F (F.eval f.base) (w 0) (w i) (w (i+1)))=0 := by
  rw [h.interior last (Border.residual F (F.eval f.base) (w 0))
    (by intro x;simp [Border.residual,Shadow.turn]) (by intro x;simp [Border.residual,Shadow.turn])]
  have eq : (∑ i, f.A i*(f.xyz F.eval i-3*F.eval f.base))=0 := by
    simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,affineArea]
    ring
  simpa only [Fan.A,Fan.xyz,h.first,Border.residual] using eq

theorem Data.baseMean (s : Data u m k) (det : 0 < Shadow.turn p A B)
    (h : Base (lift p A B u) (m+k) f) :
    0 < area u (m+k) a ∧ f.base=centre p A B u (m+k) := by
  have last : lift p A B u (m+k)=lift p A B u 0 := congrArg (embed p A B) s.closed
  have st : lift p A B u 0=embed p A B a := congrArg (embed p A B) s.first
  have q := h.positive last
  rw [st,areaScale] at q
  have v := pos_of_mul_pos_right q det.le
  refine ⟨v,identify det v ?_⟩
  intro F
  have t := h.residual last F
  rw [st] at t
  exact t

end
end Chord
