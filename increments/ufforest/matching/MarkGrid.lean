import PairGrid
/-!
Uniform sign for a matching of direct cross edges iff the finite
grid certificate holds with those weights removed. The version
for six or more vertices has the binders of batch 408653, H2.
Liuning Peng with OpenAI Codex (GPT-6).
-/
namespace ForestStability
open SimpleGraph ForestStability.Interval
variable {W : Type} [Fintype W] [DecidableEq W]

def Segments (W : Type) [Fintype W] [DecidableEq W] : Prop :=
  ∀ (w : Sym2 W → ℝ), (∀ g, 0 ≤ w g) →
  ∀ (a b c d : W), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
  w s(a,b) = 0 → w s(c,d) = 0 →
  w s(a,c)*w s(a,d) = 0 → w s(b,c)*w s(b,d) = 0 →
  w s(a,c)*w s(b,c) = 0 → w s(a,d)*w s(b,d) = 0 →
  0 ≤ gap w s(a,b) s(c,d)

def MatchedGrid (W : Type) [Fintype W] [DecidableEq W] : Prop :=
  ∀ (w : Sym2 W → ℝ), (∀ g, 0 ≤ w g) →
  ∀ (a b c d : W), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
  w s(a,b) = 0 → w s(c,d) = 0 → w s(a,c) = 0 →
  w s(a,d) = 0 → w s(b,c) = 0 → w s(b,d) = 0 →
  GridTest (fun x y => gap (two w s(a,c) s(b,d) x y) s(a,b) s(c,d))

omit [Fintype W] in
lemma keepEnds {a b c d : W}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (w : Sym2 W → ℝ) (hw : ∀ k, 0 ≤ w k) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let v := two w s(a,c) s(b,d) x y
    (∀ k, 0 ≤ v k) ∧ v s(a,b) = w s(a,b) ∧ v s(c,d) = w s(c,d) ∧
      v s(a,d) = w s(a,d) ∧ v s(b,c) = w s(b,c) := by
  have step (k : Sym2 W) (g : k ≠ s(a,c)) (h : k ≠ s(b,d)) :
      two w s(a,c) s(b,d) x y k = w k := by simp [two,g,h]
  refine ⟨?_,step _ (by simp [bc,ac]) (by simp [ab,ad]),
    step _ (by simp [ac.symm,ad.symm]) (by simp [bc.symm,cd]),
    step _ (by simp [cd.symm,ac]) (by simp [ab,ad]),
    step _ (by simp [ab.symm,bc]) (by simp [cd,bd])⟩
  intro k
  dsimp only [two]
  rw [Function.update_apply,Function.update_apply]
  split_ifs <;> first | assumption | exact hw _

theorem segments_iff_grid : Segments W ↔ MatchedGrid W := by
  constructor
  · intro sign w hw a b c d ab ac ad bc bd cd we wf _ wad wbc _
    have ne : s(a,c) ≠ s(b,d) := by simp [ab,ad]
    apply (gridComparison w _ _ _ _ (by simp [ac]) (by simp [bd]) ne).mpr
    intro x hx y hy
    obtain ⟨hv,ve,vf,va,vb⟩ := keepEnds ab ac ad bc bd cd w hw x y hx hy
    have ha := va.trans wad
    have hb := vb.trans wbc
    exact sign _ hv _ _ _ _ ab ac ad bc bd cd (ve.trans we) (vf.trans wf)
      (by rw [ha,mul_zero]) (by rw [hb,zero_mul]) (by rw [hb,mul_zero]) (by rw [ha,zero_mul])
  intro grid w hw a b c d ab ac ad bc bd cd we wf za zb zc zd
  have one (i j : W) (ai : a ≠ i) (aj : a ≠ j) (bi : b ≠ i) (bj : b ≠ j) (ij : i ≠ j)
      (f : w s(i,j) = 0) (aj0 : w s(a,j) = 0) (bi0 : w s(b,i) = 0) :
      0 ≤ gap w s(a,b) s(i,j) := by
    let g := s(a,i)
    let h := s(b,j)
    have ne : g ≠ h := by simp [g,h,ab,aj]
    let v := two w g h 0 0
    obtain ⟨hv,ve,vf,va,vb⟩ := keepEnds ab ai aj bi bj ij w hw 0 0 le_rfl le_rfl
    have vg : v g = 0 := by simp [v,two,ne]
    have vh : v h = 0 := by simp [v,two]
    have k := grid v hv a b i j ab ai aj bi bj ij (ve.trans we) (vf.trans f) vg
      (va.trans aj0) (vb.trans bi0) vh
    have back : two v g h (w g) (w h) = w := by
      ext u
      by_cases uh : u = h
      · simp [two,uh]
      by_cases ug : u = g
      · simp [two,ug,ne]
      simp [two,uh,ug,v]
    have done := (gridComparison v _ _ g h (by simp [g,ai]) (by simp [h,bj]) ne).mp k
      (w g) (hw _) (w h) (hw _)
    rw [back] at done
    exact done
  by_cases r : w s(a,d) = 0 ∧ w s(b,c) = 0
  · exact one c d ac ad bc bd cd wf r.1 r.2
  have other : w s(a,c) = 0 ∧ w s(b,d) = 0 := by
    simp only [mul_eq_zero] at za zb zc zd
    tauto
  have sym : s(d,c) = s(c,d) := Sym2.eq_swap
  have k := one d c ad ac bd bc cd.symm (by rw [sym]; exact wf) other.1 other.2
  rwa [sym] at k

end ForestStability
