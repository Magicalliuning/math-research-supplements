import Ray

/-!
Triangle moves for the weighted extension polynomial.
Liuning Peng, with OpenAI Codex (GPT-6). The incident direction is
from I. O. Bado, Triangle removal and edge correlations, Section 3.
The cancellation here works for arbitrary real activities.
-/
namespace ForestStability
open SimpleGraph

variable {W : Type}
lemma replaceAlong {T : Set (Sym2 W)} {a b c : W} (ab : a ≠ b) (ac : a ≠ c)
    (p : (fromEdgeSet T).Reachable b c) (n : s(a,b) ∉ T) (m : s(a,c) ∉ T) :
    (fromEdgeSet (insert s(a,b) T)).IsAcyclic ↔ (fromEdgeSet (insert s(a,c) T)).IsAcyclic := by
  rw [insert_valid _ _ _ ab n,insert_valid _ _ _ ac m]
  exact and_congr_right fun _ => not_congr ⟨fun h => h.trans p,fun h => h.trans p.symm⟩

variable [Fintype W] [DecidableEq W]

omit [DecidableEq W] in
lemma swapForced {w : Sym2 W → ℝ} {Q : Set (Sym2 W)} {a b c : W}
    (ab : a ≠ b) (ac : a ≠ c) (p : (fromEdgeSet Q).Reachable b c)
    (n : s(a,b) ∉ Q) (m : s(a,c) ∉ Q) (x : w s(a,b) = 0) (y : w s(a,c) = 0) :
    wZ w (insert s(a,b) Q) = wZ w (insert s(a,c) Q) := by
  unfold wZ
  refine Finset.sum_congr rfl fun F _ => ?_
  by_cases z : ∏ g ∈ F, w g = 0
  · simp [z]
  have xb : s(a,b) ∉ F := fun h => z (Finset.prod_eq_zero h x)
  have yc : s(a,c) ∉ F := fun h => z (Finset.prod_eq_zero h y)
  have eq : (∀ g ∈ F, ¬ g.IsDiag ∧ g ∉ insert s(a,b) Q) ↔
      (∀ g ∈ F, ¬ g.IsDiag ∧ g ∉ insert s(a,c) Q) := by
    refine forall_congr' fun g => forall_congr' fun hg => ?_
    have h : g ≠ s(a,b) := fun e => xb (e ▸ hg)
    have k : g ≠ s(a,c) := fun e => yc (e ▸ hg)
    simp only [Set.mem_insert_iff,h,k,false_or]
  have t : (fromEdgeSet (Q ∪ (F : Set (Sym2 W)))).Reachable b c :=
    p.mono (fromEdgeSet_mono Set.subset_union_left)
  rw [eq,Set.insert_union,Set.insert_union,
    replaceAlong ab ac t (fun h => h.elim n xb) (fun h => h.elim m yc)]

omit [DecidableEq W] in
lemma zeroForced {w : Sym2 W → ℝ} {Q : Set (Sym2 W)} (h : ¬ (fromEdgeSet Q).IsAcyclic) :
    wZ w Q = 0 := by
  unfold wZ
  refine Finset.sum_eq_zero fun F _ => ?_
  exact if_neg (fun k => h (k.2.anti (fromEdgeSet_mono Set.subset_union_left)))

noncomputable def two (w : Sym2 W → ℝ) (g h : Sym2 W) (x y : ℝ) :=
  Function.update (Function.update w g x) h y

lemma expandTwo {w : Sym2 W → ℝ} {Q : Set (Sym2 W)} {g h : Sym2 W}
    (ng : ¬g.IsDiag) (nh : ¬h.IsDiag) (ne : g ≠ h) (wg : w g = 0) (wh : w h = 0)
    (qg : g ∉ Q) (qh : h ∉ Q) (x y : ℝ) :
    wZ (two w g h x y) Q =
      wZ w Q + x * wZ w (insert g Q) + y * wZ w (insert h Q) +
        x * y * wZ w (insert g (insert h Q)) := by
  have u : Function.update w g 0 = w := by rw [← wg,Function.update_eq_self]
  have v : Function.update (Function.update w g x) h 0 = Function.update w g x := by
    have z : Function.update w g x h = 0 := by simp [ne.symm,wh]
    rw [← z,Function.update_eq_self]
  have n : g ∉ insert h Q := by simp [ne,qg]
  rw [two,wZ_update_single _ Q h nh qh,v,wZ_update_single w Q g ng qg,
    wZ_update_single w (insert h Q) g ng n,u]
  ring

set_option maxHeartbeats 650000 in
lemma triangleCounts {w : Sym2 W → ℝ} {Q : Set (Sym2 W)} {a c d : W}
    (ac : a ≠ c) (ad : a ≠ d) (cd : c ≠ d)
    (wg : w s(a,c) = 0) (wh : w s(a,d) = 0) (wf : w s(c,d) = 0)
    (qg : s(a,c) ∉ Q) (qh : s(a,d) ∉ Q) (qf : s(c,d) ∉ Q) :
    ∃ n p q s b : ℝ, ∀ x y : ℝ,
      wZ (two w s(a,c) s(a,d) x y) Q = n + x*p + y*q + x*y*s ∧
      wZ (two w s(a,c) s(a,d) x y) (insert s(c,d) Q) = b + (x+y)*s := by
  let g := s(a,c)
  let h := s(a,d)
  let f := s(c,d)
  have gh : g ≠ h := by simp [g,h,cd,ad]
  have gf : g ≠ f := by simp [g,f,ac,ad]
  have hf : h ≠ f := by simp [h,f,ac,ad]
  have ng : ¬g.IsDiag := by simp [g,ac]
  have nh : ¬h.IsDiag := by simp [h,ad]
  have gp : (fromEdgeSet (insert g Q)).Reachable a c :=
    Adj.reachable ((fromEdgeSet_adj _).mpr ⟨Set.mem_insert _ _,ac⟩)
  have hp : (fromEdgeSet (insert h Q)).Reachable a d :=
    Adj.reachable ((fromEdgeSet_adj _).mpr ⟨Set.mem_insert _ _,ad⟩)
  have gfq : g ∉ insert f Q := by simp [gf,show g ∉ Q from qg]
  have hfq : h ∉ insert f Q := by simp [hf,show h ∉ Q from qh]
  have right : wZ w (insert h (insert f Q)) = wZ w (insert g (insert h Q)) := by
    have k := swapForced (w := w) (a := c) cd ac.symm hp.symm
      (by change f ∉ insert h Q; simp [hf.symm,show f ∉ Q from qf])
      (by rw [Sym2.eq_swap]; change g ∉ insert h Q; simp [gh,show g ∉ Q from qg])
      wf (by rw [Sym2.eq_swap]; exact wg)
    rw [show s(c,a) = g from Sym2.eq_swap] at k
    rw [Set.insert_comm h f]
    exact k
  have left : wZ w (insert g (insert f Q)) = wZ w (insert g (insert h Q)) := by
    have k := swapForced (w := w) (a := d) cd.symm ad.symm gp.symm
      (by rw [Sym2.eq_swap]; change f ∉ insert g Q; simp [gf.symm,show f ∉ Q from qf])
      (by rw [Sym2.eq_swap]; change h ∉ insert g Q; simp [gh.symm,show h ∉ Q from qh])
      (by rw [Sym2.eq_swap]; exact wf) (by rw [Sym2.eq_swap]; exact wh)
    rw [show s(d,c) = f from Sym2.eq_swap,show s(d,a) = h from Sym2.eq_swap] at k
    rw [Set.insert_comm g f,Set.insert_comm g h]
    exact k
  have zero : wZ w (insert g (insert h (insert f Q))) = 0 := by
    apply zeroForced
    rw [show insert g (insert h (insert f Q)) = insert f (insert g (insert h Q)) by
      ext; simp only [Set.mem_insert_iff]; tauto]
    have fresh : f ∉ insert g (insert h Q) := by simp [gf.symm,hf.symm,show f ∉ Q from qf]
    rw [insert_valid _ _ _ cd fresh]
    have pa : (fromEdgeSet (insert g (insert h Q))).Reachable a c :=
      Adj.reachable ((fromEdgeSet_adj _).mpr ⟨Set.mem_insert _ _,ac⟩)
    exact fun k => k.2 (pa.symm.trans (hp.mono (fromEdgeSet_mono (Set.subset_insert g _))))
  refine ⟨wZ w Q,wZ w (insert g Q),wZ w (insert h Q),wZ w (insert g (insert h Q)),
    wZ w (insert f Q),fun x y => ⟨expandTwo ng nh gh wg wh qg qh x y,?_⟩⟩
  rw [expandTwo ng nh gh wg wh gfq hfq,left,right,zero]
  ring

end ForestStability
