import Raw
import Nineteen

/-!
# Invisible changes and the four-point real inequality

The final polynomial is the cleared form for labels a,b,c,d = 0,1,2,3
of I. Bolívar Centeno, DOI 10.5281/zenodo.25731986, Theorem 1.2.
We verify factorization through the observable counts. We do not
invoke or prove the positive semidefinite bound here.
Liuning Peng with OpenAI Codex (GPT-6).
-/

namespace ForestWords.Four

/-- An integer change of partition masses. -/
def along (t : ℤ) (i : Fin 15) :=
  if h : i.val < 14 then -(eta ⟨i.val,h⟩ * t) else t

lemma alongSmall (t : ℤ) (j : Idx) : along t j.castSucc = -(eta j * t) := by
  rw [along,dif_pos (show j.castSucc.val < 14 from j.isLt)]
  rfl

theorem invisible (a b : Table) : visible a = visible b ↔
    ∀ i, b i - a i = along (b 14-a 14) i := by
  constructor
  · intro h i
    by_cases hi : i.val < 14
    · let j : Idx := ⟨i.val,hi⟩
      change b j.castSucc - a j.castSucc = along (b 14-a 14) j.castSucc
      rw [alongSmall]
      have u := congrFun h j
      unfold visible at u
      linarith only [u]
    · have eq : i = 14 := by omega
      rw [eq]
      rfl
  · intro h
    funext i
    have u := h i.castSucc
    rw [alongSmall] at u
    unfold visible
    linarith only [u]

theorem kernel_iff {V : Type} {p : Port → V} (inj : Function.Injective p)
    (l k : List (Edge V)) :
    (∀ t : Probe, score Eq (t.map (send p) ++ l) [] = score Eq (t.map (send p) ++ k) []) ↔
    (∀ i, raw p k i - raw p l i = along (raw p k 14 - raw p l 14) i) := by
  rw [← optional_iff inj,← invisible,← raw_iff]
  constructor
  · intro h
    funext i
    exact congrArg Nat.cast (h i)
  · intro h i
    have e : (obs p l i.castSucc : ℤ) = obs p k i.castSucc := congrFun h i
    exact Nat.cast_inj.mp e

theorem rawRange {V : Type} (p : Port → V) (l : List (Edge V)) :
    let r := raw p l
    let v := visible r
    max 0 (max (-v 11) (max (-v 12) (-v 13))) ≤ r 14 ∧
      r 14 ≤ min (v 7) (min (v 8) (min (v 9) (v 10))) := by
  let r := raw p l
  have nn (i : Fin 15) : 0 ≤ r i := Int.natCast_nonneg _
  have small (j : Idx) (he : eta j = 1) : r 14 ≤ visible r j := by
    rw [visible,he,one_mul]
    exact le_add_of_nonneg_left (nn _)
  have large (j : Idx) (he : eta j = -1) : -visible r j ≤ r 14 := by
    rw [visible,he,neg_one_mul]
    linarith only [nn j.castSucc]
  refine ⟨max_le (nn _) (max_le (large 11 rfl) (max_le (large 12 rfl) (large 13 rfl))),
    le_min (small 7 rfl) (le_min (small 8 rfl) (le_min (small 9 rfl) (small 10 rfl)))⟩

def centered (a : Table) : ℤ × ℤ × ℤ :=
  let rho := a 1*a 6-a 0*a 11
  let sigma := a 2*a 5-a 0*a 12
  let tau := a 3*a 4-a 0*a 14
  let abc := a 0*a 7-a 1*a 2-a 1*a 4-a 2*a 4
  let abd := a 0*a 8-a 1*a 3-a 1*a 5-a 3*a 5
  (abc-rho,2*rho-sigma-tau,abd-rho)

def reducedMatrix (v : Vec) : ℤ × ℤ × ℤ :=
  let rho := v 1*v 6-v 0*v 11
  let sigma := v 2*v 5-v 0*v 12
  let tau := v 3*v 4
  let abc := v 0*v 7-v 1*v 2-v 1*v 4-v 2*v 4
  let abd := v 0*v 8-v 1*v 3-v 1*v 5-v 3*v 5
  (abc-rho,2*rho-sigma-tau,abd-rho)

theorem centeredEq (a : Table) : centered a = reducedMatrix (visible a) := by
  have z (j : Idx) (k : Fin 15) (e : j.castSucc = k) (t : ℤ) (u : eta j = t) :
      visible a j = a k + t*a 14 := by rw [visible,e,u]
  unfold centered reducedMatrix
  rw [z 0 0 rfl 0 rfl,z 1 1 rfl 0 rfl,z 2 2 rfl 0 rfl,z 3 3 rfl 0 rfl,
    z 4 4 rfl 0 rfl,z 5 5 rfl 0 rfl,z 6 6 rfl 0 rfl,z 7 7 rfl 1 rfl,z 8 8 rfl 1 rfl,
    z 11 11 rfl (-1) rfl,z 12 12 rfl (-1) rfl]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

theorem centeredInvariant {V : Type} (p : Port → V) {l k : List (Edge V)}
    (h : signature p l = signature p k) : centered (raw p l) = centered (raw p k) := by
  rw [centeredEq,centeredEq,(raw_iff _ _ _).mp h]

end ForestWords.Four
