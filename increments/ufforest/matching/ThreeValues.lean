import Triangle
import Fixed

/-! A three-evaluation certificate for eliminating an incident pair
of direct cross edges on a fixed vertex set. Liuning Peng with
OpenAI Codex (GPT-6). See I. O. Bado, Section 3. -/

namespace ForestStability
open SimpleGraph
variable {W : Type} [Fintype W] [DecidableEq W]

set_option maxHeartbeats 900000 in
lemma cubicCancels (D : ℝ → ℝ) (N P Q S B M I J K U X Y z r : ℝ)
    (eq : ∀ t, let x := X*t-z
               let y := Y*t-r
               D t = (M+x*I+y*J+x*y*K)*(B+(x+y)*S) -
                 (N+x*P+y*Q+x*y*S)*(U+(x+y)*K)) :
    ∃ a b c : ℝ, ∀ t, D t = a + b*t + c*t^2 := by
  let L := I*B-P*U+M*S-N*K
  let R := J*B-Q*U+M*S-N*K
  let T := I*S-P*K
  let V := J*S-Q*K
  let H := K*B-S*U+T+V
  refine ⟨M*B-N*U-L*z-R*r+T*z^2+H*z*r+V*r^2,
    L*X+R*Y-2*T*X*z-H*(X*r+Y*z)-2*V*Y*r,T*X^2+H*X*Y+V*Y^2,?_⟩
  intro t
  rw [eq]
  dsimp only [L,R,H,T,V]
  ring

set_option maxHeartbeats 800000 in
theorem incidentQuadratic (w : Sym2 W → ℝ) {a b c d : W}
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (wf : w s(c,d) = 0) (z r : ℝ) :
    ∃ m n p : ℝ, ∀ t : ℝ,
      gap (turn w s(a,c) s(a,d) z r t) s(a,b) s(c,d) = m + n*t + p*t^2 := by
  let g := s(a,c)
  let h := s(a,d)
  let v := two w g h 0 0
  have ne : g ≠ h := by simp [g,h,cd,ad]
  have fg : s(c,d) ≠ g := by simp [g,ac.symm,ad.symm]
  have fh : s(c,d) ≠ h := by simp [h,ac.symm,ad.symm]
  have vg : v g = 0 := by simp [v,two,ne]
  have vh : v h = 0 := by simp [v,two]
  have vf : v s(c,d) = 0 := by simp [v,two,fg,fh,wf]
  have reset (x y : ℝ) : two w g h x y = two v g h x y := by
    ext k
    by_cases kh : k = h
    · simp [kh,two]
    by_cases kg : k = g
    · simp [kg,two,ne]
    simp [two,v,kh,kg]
  obtain ⟨N,P,Q,S,B,w₀⟩ := triangleCounts (Q := ∅) ac ad cd vg vh vf
    (by simp) (by simp) (by simp)
  obtain ⟨M,I,J,K,U,w₁⟩ := triangleCounts (Q := {s(a,b)}) ac ad cd vg vh vf
    (by simp [bc.symm,ac.symm]) (by simp [bd.symm,ad.symm]) (by simp [ac.symm,bc.symm])
  refine cubicCancels _ N P Q S B M I J K U (w g+z) (w h+r) z r ?_
  intro t
  let x := (w g+z)*t-z
  let y := (w h+r)*t-r
  change gap (two w g h x y) s(a,b) s(c,d) = _
  have e := (w₀ x y).2
  have f := (w₁ x y).2
  rw [show insert s(c,d) (∅ : Set (Sym2 W)) = {s(c,d)} by ext; simp] at e
  rw [show insert s(c,d) ({s(a,b)} : Set (Sym2 W)) = {s(a,b),s(c,d)} from Set.pair_comm _ _] at f
  rw [gap,reset,(w₀ x y).1,(w₁ x y).1,e,f]

theorem threeChecks (D : ℝ → ℝ) (q : ∃ m n p : ℝ, ∀ t, D t = m+n*t+p*t^2) :
    RayCheck D ↔ D 0 ≤ 0 ∧ 0 ≤ second D := by
  obtain ⟨m,n,p,h⟩ := q
  refine ⟨fun k => ⟨k.1,k.2.1⟩,fun k => ⟨k.1,k.2,?_,?_⟩⟩ <;>
    unfold second <;> simp only [h] <;> ring

def ThreeSamples (W : Type) [Fintype W] [DecidableEq W] : Prop :=
  ∀ (w : Sym2 W → ℝ), (∀ g, 0 ≤ w g) →
    ∀ (a b c d : W), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    w s(a,b) = 0 → w s(c,d) = 0 → 0 < w s(a,c) → 0 < w s(a,d) →
    ∃ z r : ℝ, 0 < z ∧ 0 < r ∧
      let D := fun t => gap (turn w s(a,c) s(a,d) z r t) s(a,b) s(c,d)
      D 0 ≤ 0 ∧ 0 ≤ second D

theorem incident_iff_three : IncidentRay W ↔ ThreeSamples W := by
  constructor
  · intro k w hw a b c d ab ac ad bc bd cd za zf hg hh
    obtain ⟨z,r,hz,hr,h⟩ := k w hw a b c d ab ac ad bc bd cd za zf hg hh
    exact ⟨z,r,hz,hr,h.1,h.2.1⟩
  · intro k w hw a b c d ab ac ad bc bd cd za zf hg hh
    obtain ⟨z,r,hz,hr,h⟩ := k w hw a b c d ab ac ad bc bd cd za zf hg hh
    exact ⟨z,r,hz,hr,(threeChecks _ (incidentQuadratic w ac ad bc bd cd zf z r)).mpr h⟩

end ForestStability
