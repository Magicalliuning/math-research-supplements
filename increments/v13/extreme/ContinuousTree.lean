import Blend
import CubeMap
import FixedRoot

/-!
One continuous family includes every earlier-parent tree. One coordinate
per non-root selects a convex combination of predecessors. Three more
choose the weak step. Only the first-moment and full-dimension tests
remain. No branch list is needed.
-/
noncomputable section
namespace V13.Orbit.Motion

abbrev Controls (n : ℕ) := Fin n → ℝ × E
def bounded {n : ℕ} (c : Controls n) :=
  ∀ i, 0 ≤ (c i).1 ∧ (c i).1 ≤ 1 ∧ ∀ j, |(c i).2 j| ≤ 1

def controlsAt {n : ℕ} (c : Controls n) : Labels n → ℝ × E :=
  Fin.cons (0,0) c

def update {n : ℕ} (c : Controls n) (Y : Labels n → E) (i : Labels n) :=
  if i=0 then north else
    send (ballMap (controlsAt c i).2)
      (blend Y i (((n+1:ℕ):ℝ)*(controlsAt c i).1))

def stage {n : ℕ} (c : Controls n) : ℕ → Labels n → E
  | 0 => fun _ => north
  | m+1 => update c (stage c m)

def output {n : ℕ} (c : Controls n) := stage c n

variable {n : ℕ} {c : Controls n} {X Y : Labels n → E} {p : Tree n}

theorem updateAgree (c : Controls n) (i : Labels n) (h : ∀ j, j < i → X j = Y j) :
    update c X i = update c Y i := by
  unfold update
  rw [blendCongr i _ h]

theorem atRoot (c : Controls n) (m : ℕ) : stage c m 0 = north := by
  cases m <;> simp [stage,update]

theorem fixedUnique (c : Controls n) (eq : ∀ i, update c X i = X i) (i : Labels n)
    {s : ℕ} (le : i.val ≤ s) : stage c s i = X i := by
  induction s generalizing i with
  | zero =>
    have z : i=0 := Fin.ext (Nat.eq_zero_of_le_zero le)
    rw [z,atRoot,← eq 0,update,if_pos rfl]
  | succ s ih =>
    rw [stage]
    refine (updateAgree c i (fun j hj => ih j ?_)).trans (eq i)
    exact Nat.le_of_lt_succ ((show j.val < i.val from hj).trans_le le)

theorem outputFixed (c : Controls n) (i : Labels n) : update c (output c) i = output c i := by
  have st (s : ℕ) (j : Labels n) (h : j.val ≤ s) : stage c (s+1) j = stage c s j := by
    induction s generalizing j with
    | zero =>
      have z : j=0 := Fin.ext (Nat.eq_zero_of_le_zero h)
      rw [z,atRoot,atRoot]
    | succ s ih =>
      rw [stage]
      conv_rhs => rw [stage]
      exact updateAgree c j fun a hj =>
        ih a (Nat.le_of_lt_succ ((show a.val < j.val from hj).trans_le h))
  exact st n i (Nat.le_of_lt_succ i.isLt)

theorem outputSteps (c : Controls n) :
    ∃ p : Tree n, forward p ∧ ∀ i, i ≠ 0 → canStep (output c (p i)) (output c i) := by
  have each (i : Labels n) : ∃ j : Labels n, (i=0 → j=0) ∧
      (i ≠ 0 → j < i ∧ canStep (output c j) (output c i)) := by
    by_cases e : i=0
    · exact ⟨0,fun _ => rfl,fun ne => False.elim (ne e)⟩
    let t := ((n+1:ℕ):ℝ)*(controlsAt c i).1
    obtain ⟨j,hj,b⟩ := blendDominated (output c) e t (output c i)
    have eq := outputFixed c i
    rw [update,if_neg e] at eq
    have le := sends (ballMap (controlsAt c i).2) (blend (output c) i t) (mapsBall _)
    have eq' : send (ballMap (controlsAt c i).2) (blend (output c) i t) = output c i := eq
    rw [eq'] at le
    exact ⟨j,fun h => False.elim (e h),fun _ => ⟨hj,le.trans b⟩⟩
  choose q z h using each
  exact ⟨q,⟨z 0 rfl,fun i n => (h i n).1⟩,fun i n => (h i n).2⟩

theorem encode (order : forward p) (root : X 0=north)
    (steps : ∀ i, i ≠ 0 → canStep (X (p i)) (X i)) :
    ∃ c : Controls n, bounded c ∧ output c=X := by
  have each (i : Fin n) : ∃ x : E, (∀ j, |x j| ≤ 1) ∧
      send (ballMap x) (X (p i.succ)) = X i.succ := by
    obtain ⟨u,nu,e⟩ := stepBall.mp (steps i.succ (Fin.succ_ne_zero i))
    obtain ⟨x,h,q⟩ := allBall nu
    exact ⟨x,h,by rw [q,e]⟩
  choose a box hit using each
  let c : Controls n := fun i => (((p i.succ).val:ℝ) / ((n+1:ℕ):ℝ),a i)
  have pos : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
  refine ⟨c,fun i => ⟨div_nonneg (Nat.cast_nonneg _) pos.le,?_,box i⟩,?_⟩
  · change ((p i.succ).val:ℝ) / ((n+1:ℕ):ℝ) ≤ 1
    rw [div_le_iff₀ pos,one_mul]
    exact_mod_cast (p i.succ).isLt.le
  have eq (i : Labels n) : update c X i=X i := by
    induction i using Fin.cases with
    | zero => rw [update,if_pos rfl,root]
    | succ i =>
      rw [update,if_neg (Fin.succ_ne_zero i)]
      have q : controlsAt c i.succ = c i := by simp [controlsAt]
      rw [q]
      change send (ballMap (a i)) (blend X i.succ (((n+1:ℕ):ℝ) *
        (((p i.succ).val:ℝ) / ((n+1:ℕ):ℝ)))) = X i.succ
      rw [mul_div_cancel₀ _ pos.ne',chooseVertex X (order.2 _ (Fin.succ_ne_zero i))]
      exact hit i
  exact funext fun i => fixedUnique c eq i (Nat.le_of_lt_succ i.isLt)

theorem continuousTest (n : ℕ) :
    minimum ≤ n+1 ↔ ∃ c : Controls n, bounded c ∧ balance (output c) north := by
  rw [rawCount]
  constructor
  · rintro ⟨p,v,order,pass⟩
    obtain ⟨X,hx,b,steps⟩ := (fixed_iff order).mp ⟨v,pass⟩
    obtain ⟨c,bd,eq⟩ := encode order hx steps
    exact ⟨c,bd,eq.symm ▸ b⟩
  rintro ⟨c,_,b⟩
  obtain ⟨p,order,steps⟩ := outputSteps c
  obtain ⟨v,h⟩ := (fixed_iff order).mpr ⟨output c,atRoot _ _,b,steps⟩
  exact ⟨p,v,order,h⟩

theorem continuous13 :
    minimum ≤ 13 ↔ ∃ c : Controls 12, bounded c ∧ balance (output c) north := continuousTest 12

end V13.Orbit.Motion
#print axioms V13.Orbit.Motion.outputSteps
#print axioms V13.Orbit.Motion.encode
#print axioms V13.Orbit.Motion.continuousTest
#print axioms V13.Orbit.Motion.continuous13
