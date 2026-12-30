import Axes

namespace Chord
open Shadow Border
open Lens (O)
noncomputable section

open MeasureTheory

def layer (w : ℕ → P) (p : P) (s : ℝ) := fun i => mixP (w i) p s
def Solid (w : ℕ → P) (n : ℕ) (tip : V) (x : V) :=
  ∃ s ∈ Set.Icc (0:ℝ) 1, ∃ y, Body w n y ∧ x.p=mixP y tip.p s ∧ x.z=tip.z*s

variable {w : ℕ → P} {p x : P} {n : ℕ} {s : ℝ}

theorem layerBody (w : ℕ → P) (n : ℕ) (p x : P) (s : ℝ) :
    Body (layer w p s) n x ↔ ∃ y, Body w n y ∧ x=mixP y p s := by
  have commute (a b : P) (t : ℝ) :
      mixP (mixP a p s) (mixP b p s) t=mixP (mixP a b t) p s := by
    simp only [mixP,P.mk.injEq];constructor <;> ring
  constructor
  · intro e
    induction e with
    | vertex i h => exact ⟨w i,.vertex i h,rfl⟩
    | blend _ _ t a b x y =>
      obtain ⟨i,h,rfl⟩ := x
      obtain ⟨j,k,rfl⟩ := y
      exact ⟨_,.blend h k t a b,commute i j t⟩
  rintro ⟨y,g,rfl⟩
  induction g with
  | vertex i h => exact .vertex i h
  | blend _ _ t a b x y =>
    rw [← commute]
    exact .blend x y t a b

theorem actual (w : ℕ → P) (n : ℕ) (tip : V) (high : 0<tip.z)
    (x : P) (h : s ∈ Set.Icc (0:ℝ) 1) :
    Solid w n tip ⟨x,tip.z*s⟩ ↔ Body (layer w tip.p s) n x := by
  rw [layerBody]
  constructor
  · rintro ⟨t,_,y,hy,e,g⟩
    have q : s=t := mul_left_cancel₀ high.ne' g
    exact ⟨y,hy,by rw [q];exact e⟩
  rintro ⟨y,hy,e⟩
  exact ⟨s,h,y,hy,e,rfl⟩

theorem layerD (w : ℕ → P) (p c : P) (s : ℝ) (i : ℕ) :
    D (layer w p s) i (mixP c p s)=(1-s)^2*D w i c := by
  simp only [D,Shadow.turn,layer,mixP];ring

theorem Polygon.layer (r : Polygon w n) (p : P) (g : s<1) :
    Polygon (Chord.layer w p s) n := by
  have h := sq_pos_of_pos (sub_pos.mpr g)
  have e (i j : ℕ) : D (Chord.layer w p s) i (Chord.layer w p s j)=(1-s)^2*D w i (w j) :=
    layerD _ _ _ _ _
  refine ⟨by simp [Chord.layer,r.last],?_,?_⟩
  · intro i hi j hj;rw [e];exact mul_nonneg h.le (r.side i hi j hj)
  · intro i hi j hj ne;rw [e,e,← mul_add];exact mul_pos h (r.separate i hi j hj ne)

theorem tipWidth (w : ℕ → P) (n : ℕ) (p : P) (t : ℝ) :
    width (layer w p 1) n t=0 ∧ xwidth (layer w p 1) n t=0 := by
  have a : ∀ i, layer w p 1 i=p := by intro i;simp [layer,mixP]
  have collapsed {v : ℕ → P} {c : P} (h : ∀ i, v i=c) : width v n t=0 := by
    have unique {x : P} (g : Body v n x) : x=c := by
      induction g with
      | vertex i _ => exact h i
      | blend _ _ s _ _ x y =>
        rw [x,y]
        cases c
        simp only [mixP,P.mk.injEq];constructor <;> ring
    have sub : slice v n t ⊆ {c.x} :=
      fun _ hx => congrArg P.x (unique (show Body v n ⟨_,t⟩ from hx))
    rw [width,measure_mono_null sub (measure_singleton _),ENNReal.toReal_zero]
  exact ⟨collapsed a,collapsed (c:=spin p) (fun i => congrArg spin (a i))⟩

theorem Polygon.layers (r : Polygon w n) (p : P) (F : Form) (g : s≤1) :
    inputArea (Chord.layer w p s) n = (1-s)^2*inputArea w n ∧
    inputMoment (Chord.layer w p s) n F =
      (1-s)^2*((1-s)*inputMoment w n F+s*F.eval p*inputArea w n) := by
  rcases g.eq_or_lt with a'|a'
  · subst s
    simp [inputMoment,inputArea,fun t => (tipWidth w n p t).1,fun t => (tipWidth w n p t).2]
  have k := r.layer p a'
  have h := k.volume
  rw [areaShift k.last a (mixP a p s)] at h
  unfold area at h
  simp_rw [layerD,← Finset.mul_sum] at h
  have w1 : 2*inputArea (Chord.layer w p s) n=(1-s)^2*area w n a := h
  have w2 : 2*inputArea w n=area w n a := r.volume
  have m := k.moments F
  rw [massShift k.last a (mixP a p s)] at m
  have z : mass (Chord.layer w p s) n (mixP a p s) F.eval =
      (1-s)^2*((1-s)*mass w n a F.eval+3*s*F.eval p*area w n a) := by
    unfold mass area
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [layerD]
    simp only [Chord.layer,mixP,Form.eval];ring
  rw [z,← r.moments F,← w2] at m
  rw [← w2] at w1
  constructor <;> linarith only [m,w1]

end
end Chord
