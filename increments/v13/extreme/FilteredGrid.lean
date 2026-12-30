import RankOrder
import SpacingFilter

/-!
The discrete search can skip every map except those with earlier
parents and every lattice list lacking an eight-point spacing pattern.
This is an exact reduction of the original vertex problem.
-/
open V13.Orbit.Extreme V13.Separation V13.Tet
namespace V13.Orbit.Motion

variable {n k N : ℕ} {r : Fin n} {p : Fin n → Fin n}

def taxiI (x : P) := |x.x|+|x.y|+|x.z|

def separatedI (a : Lattice (Fin n) N) (r : Fin n) : Bool :=
  decide (∃ f : Fin 8 → Fin n, f 0=r ∧ ∀ i j, j < i →
    (N:ℤ) < 2000 * (taxiI ((actual a (f i)).minus (actual a (f j))) + 6))

def filtered (n k N : ℕ) : Bool :=
  decide (∀ p : Tree n, (p 0 = 0 ∧ ∀ j, j ≠ 0 → p j < j) →
    ∀ a : Lattice (Labels n) N, anchors a 0 = true → separatedI a 0 = true → atI a 0 p k = true)

theorem taxiCast (x : P) : (taxiI x:ℝ) = taxi x.vec := by
  simp [taxiI,taxi,P.vec,pt]

theorem taxiScale (np : 0 < N) (a : Lattice (Fin n) N) (i j : Fin n) :
    (taxiI ((actual a i).minus (actual a j)):ℝ) = (N:ℝ) * taxi (decode a i-decode a j) := by
  have h (t) : (actual a t).vec = (N:ℝ) • decode a t := scaleLabels np a t
  rw [taxiCast,P.minus_vec,h,h,← smul_sub]
  simp only [taxi,PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N),mul_add]

theorem separatedI_iff (np : 0 < N) (a : Lattice (Fin n) N) (r : Fin n) :
    separatedI a r = true ↔ spaced (decode a) r (1/N) := by
  have pos : (0:ℝ) < N := by exact_mod_cast np
  rw [separatedI,decide_eq_true_eq,spaced]
  refine exists_congr fun f => and_congr_right fun _ => forall_congr' fun i =>
    forall_congr' fun j => forall_congr' fun _ => ?_
  rw [← Int.cast_lt (R:=ℝ)]
  push_cast
  rw [taxiScale np]
  constructor <;> intro h
  · field_simp
    linarith only [h]
  field_simp at h
  linarith only [h]

theorem fromAll (np : 0 < N) (h : allI (n+1) k N = true) : filtered n k N = true := by
  rw [filtered,decide_eq_true_eq]
  intro q order a anchors _
  have test := (allI_iff np).mp h 0 q (forwardRooted order)
  have e := (meshI_iff np).mpr test
  rw [meshI,decide_eq_true_eq] at e
  exact e a anchors

theorem fromFiltered {q : Tree n} {v : Labels n → E} (order : forward q) (bx : box v 0)
    (np : 0 < N) (check : filtered n k N = true) : ¬conditioned v 0 q k := by
  intro pass
  have tree := forwardRooted order
  obtain ⟨a,b,close⟩ := gridNear np bx
  have spread := originalSpacing bx tree (conditionedAllowed pass) close.symm
  rw [filtered,decide_eq_true_eq] at check
  have t := check q order a ((anchors_iff np _ _).mpr b) ((separatedI_iff np _ _).mpr spread)
  rw [atI,decide_eq_true_eq] at t
  obtain ⟨s,w,sz,act,res⟩ := t
  have cert : integerTest (decode a) 0 q k N :=
    ⟨s,w,sz,act,residual_iff.mp ((integerEquivalent np b _ _ _ _).mp res)⟩
  exact excludesNear b bx close (integerRadius np cert) pass

theorem search (n : ℕ) : n+1 < minimum ↔ ∀ k : ℕ, ∃ N > 12000, filtered n k N = true := by
  constructor
  · intro h k
    obtain ⟨M,t⟩ := eventualAll h k
    exact ⟨M+12001,by omega,fromAll (by omega) (t _ (by omega))⟩
  intro tests
  apply (forwardCount _).mpr
  intro q order v bx
  by_contra pass
  obtain ⟨K,h⟩ := allLarge.mp pass
  obtain ⟨N,nz,t⟩ := tests K
  exact fromFiltered order bx (by omega : 0 < N) t (h K le_rfl)

theorem fourteen : minimum = 14 ↔ ∀ k : ℕ, ∃ N > 12000, filtered 12 k N = true := by
  rw [← search]
  have := interval.2
  omega

end V13.Orbit.Motion
#print V13.Orbit.Motion.filtered
#print axioms V13.Orbit.Motion.separatedI_iff
#print axioms V13.Orbit.Motion.fromFiltered
#print axioms V13.Orbit.Motion.search
#print axioms V13.Orbit.Motion.fourteen
