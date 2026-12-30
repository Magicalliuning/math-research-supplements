import ProjectedMatching
/-!
A finite sufficient certificate for fixed-order shrinkage.
All five entries use wZ on the given graph, without replacing them
by independent formal variables. The existence of such certificates
for every input is not assumed outside the conditional result.
Liuning Peng with OpenAI Codex (GPT-6). Inspired by Bado, Triangle
removal and edge correlations, Section 3.
-/

namespace ForestStability
open SimpleGraph

def second (D : ℝ → ℝ) := D 2 - 2 * D 1 + D 0

def RayCheck (D : ℝ → ℝ) : Prop :=
  D 0 ≤ 0 ∧ 0 ≤ second D ∧
  D 3 = D 0 + 3 * (D 1 - D 0) + 3 * second D ∧
  D 4 = D 0 + 4 * (D 1 - D 0) + 6 * second D

lemma interpolate (D : ℝ → ℝ) (a b c d e : ℝ)
    (eq : ∀ t, D t = a + b*t + c*t^2 + d*t^3 + e*t^4)
    (test : RayCheck D) (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    D t ≤ t * D 1 := by
  obtain ⟨h0,h2,h3,h4⟩ := test
  unfold second at h2 h3 h4
  simp only [eq] at h0 h2 h3 h4
  have ze : e = 0 := by linarith only [h3,h4]
  have zd : d = 0 := by linarith only [h3,h4]
  have pos : 0 ≤ c := by linarith only [h2,ze,zd]
  have sign : a ≤ 0 := by linarith only [h0]
  rw [eq,eq,ze,zd]
  linarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr
    (sign.trans (mul_nonneg lo pos)))]

variable {W : Type} [Fintype W] [DecidableEq W]
noncomputable def turn (w : Sym2 W → ℝ) (g h : Sym2 W) (z r t : ℝ) :=
  Function.update (Function.update w g ((w g + z)*t-z)) h ((w h + r)*t-r)

lemma affine (w : Sym2 W → ℝ) (g : Sym2 W) (ng : ¬g.IsDiag)
    (Q : Set (Sym2 W)) (x : ℝ) :
    wZ (Function.update w g x) Q =
    wZ (Function.update w g 0) Q +
    x * (wZ (Function.update w g 1) Q - wZ (Function.update w g 0) Q) := by
  by_cases q : g ∈ Q
  · simp only [wZ_update_mem_eq w Q g q]
    ring
  rw [wZ_update_single w Q g ng q x, wZ_update_single w Q g ng q 1]
  ring

lemma lineAt (w : Sym2 W → ℝ) (g h : Sym2 W) (ng : ¬g.IsDiag)
    (ne : g ≠ h) (Q : Set (Sym2 W)) (z y : ℝ) :
    ∃ a b : ℝ, ∀ t : ℝ,
    wZ (Function.update (Function.update w g ((w g+z)*t-z)) h y) Q = a + b*t := by
  let v := Function.update w h y
  let p := wZ (Function.update v g 0) Q
  let q := wZ (Function.update v g 1) Q - p
  refine ⟨p-z*q,(w g+z)*q,?_⟩
  intro t
  have sw (k : ℝ) : Function.update (Function.update w g k) h y = Function.update v g k := by
    ext j
    by_cases a : j = g
    · simp [a,ne]
    by_cases b : j = h
    · simp [b,ne.symm,v]
    simp [a,b,v]
  rw [sw,affine v g ng Q]
  change p + ((w g+z)*t-z)*q = _
  ring

lemma quadraticAt (w : Sym2 W → ℝ) (g h : Sym2 W) (ng : ¬g.IsDiag)
    (nh : ¬h.IsDiag) (ne : g ≠ h) (Q : Set (Sym2 W)) (z r : ℝ) :
    ∃ a b c : ℝ, ∀ t : ℝ, wZ (turn w g h z r t) Q = a+b*t+c*t^2 := by
  obtain ⟨a,b,p⟩ := lineAt w g h ng ne Q z 0
  obtain ⟨c,d,q⟩ := lineAt w g h ng ne Q z 1
  refine ⟨a-r*(c-a),b+(w h+r)*(c-a)-r*(d-b),(w h+r)*(d-b),?_⟩
  intro t
  unfold turn
  rw [affine _ h nh Q,p,q]
  ring

theorem rayBound (w : Sym2 W → ℝ) (e f g h : Sym2 W) (ng : ¬g.IsDiag)
    (nh : ¬h.IsDiag) (ne : g ≠ h) (z r : ℝ)
    (test : RayCheck (fun t => gap (turn w g h z r t) e f))
    (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    gap (turn w g h z r t) e f ≤ t * gap w e f := by
  obtain ⟨a,b,c,p⟩ := quadraticAt w g h ng nh ne {e} z r
  obtain ⟨d,i,j,q⟩ := quadraticAt w g h ng nh ne {f} z r
  obtain ⟨k,m,n,u⟩ := quadraticAt w g h ng nh ne ∅ z r
  obtain ⟨o,s,v,y⟩ := quadraticAt w g h ng nh ne {e,f} z r
  have top : turn w g h z r 1 = w := by
    unfold turn
    simp only [mul_one,add_sub_cancel_right,Function.update_eq_self]
  have bound := interpolate (fun l => gap (turn w g h z r l) e f)
    (a*d-k*o) (a*i+b*d-k*s-m*o) (a*j+b*i+c*d-k*v-m*s-n*o)
    (b*j+c*i-m*v-n*s) (c*j-n*v)
    (by intro l; unfold gap; rw [p,q,u,y]; ring) test t lo hi
  rw [top] at bound
  exact bound

theorem deleteOne (w : Sym2 W → ℝ) (e f g h : Sym2 W) (ng : ¬g.IsDiag)
    (nh : ¬h.IsDiag) (ne : g ≠ h) (z r : ℝ) (hz : 0 < z) (hr : 0 < r)
    (hg : 0 < w g) (hh : 0 < w h)
    (test : RayCheck (fun t => gap (turn w g h z r t) e f))
    (bad : gap w e f < 0) :
    ∃ x y : ℝ, 0 ≤ x ∧ x < w g ∧ 0 ≤ y ∧ y < w h ∧ (x = 0 ∨ y = 0) ∧
      gap (Function.update (Function.update w g x) h y) e f < 0 := by
  let a := w g + z
  let b := w h + r
  have ha : 0 < a := add_pos hg hz
  have hb : 0 < b := add_pos hh hr
  let t := max (z/a) (r/b)
  have pos : 0 < t := (div_pos hz ha).trans_le (le_max_left _ _)
  have ht : t < 1 := max_lt ((div_lt_iff₀ ha).mpr (by unfold a; linarith))
    ((div_lt_iff₀ hb).mpr (by unfold b; linarith))
  have x := (div_le_iff₀ ha).mp (show z/a ≤ t from le_max_left _ _)
  have y := (div_le_iff₀ hb).mp (show r/b ≤ t from le_max_right _ _)
  refine ⟨a*t-z,b*t-r,by linarith only [x],?_,by linarith only [y],?_,?_,?_⟩
  · have u := mul_lt_mul_of_pos_left ht ha
    unfold a at *
    linarith only [u]
  · have u := mul_lt_mul_of_pos_left ht hb
    unfold b at *
    linarith only [u]
  · rcases max_choice (z/a) (r/b) with k|k
    · left
      change t = _ at k
      rw [k,mul_div_cancel₀ _ ha.ne',sub_self]
    · right
      change t = _ at k
      rw [k,mul_div_cancel₀ _ hb.ne',sub_self]
  · exact (rayBound w e f g h ng nh ne z r test t pos.le ht.le).trans_lt
      (mul_neg_of_pos_of_neg pos bad)

end ForestStability
