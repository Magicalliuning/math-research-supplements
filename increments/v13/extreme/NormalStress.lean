import SecondShadow

/-!
When a feasible planar metric cannot lift, a single positive combination
of at most five tight tests measures precisely the squared normal component
of every new row. The same combination works in any number of output rows.
-/
noncomputable section
namespace V13.Orbit
variable {ι : Type} {v : ι → E} {p : ι → ι} {r : ι} {a b c n : E}

def normalStress (v : ι → E) (r : ι) (p : ι → ι) (a b n : E) :=
  ∃ (s : Finset ι) (q : ι → ℝ), s.card ≤ 5 ∧
    (∀ i ∈ s, activeOnly v r p a b i ∧ 0 ≤ q i) ∧
    ∀ u : E, Q v p s q u = (inner ℝ n u)^2

theorem normalStress_iff (span : generates a b c) (na : a ≠ 0)
    (ok : flatSteps v r p a b) (nz : n ≠ 0)
    (ha : inner ℝ n a = 0) (hb : inner ℝ n b = 0) :
    excludes v r p ↔ normalStress v r p a b n := by
  constructor
  · intro bad
    obtain ⟨s,q,sz,act,qa,ab,ac,bc,pos⟩ := (vertical_iff span na ok).mp bad
    have qb : Q v p s q b = 0 := by
      have t := projectedSum (v:=v) (p:=p) (a:=a) (b:=b) (s:=s)
        (fun i hi => (act i hi).2.1) q
      linarith only [qa,t]
    let t := (inner ℝ n c)^2 / Q v p s q c
    have tn : 0 ≤ t := div_nonneg (sq_nonneg _) pos.le
    refine ⟨s,fun i => t*q i,sz,fun i h => ⟨⟨(act i h).1,(act i h).2.1⟩,
      mul_nonneg tn (act i h).2.2⟩,fun u => ?_⟩
    have eq : Q v p s (fun i => t*q i) u = t * Q v p s q u := by
      simp only [Q,Finset.mul_sum,mul_assoc]
    obtain ⟨x,y,z,h⟩ := span u
    rw [eq,h,pure _ _ _ _ qa qb ab ac bc,inner_add_right,inner_add_right,
      inner_smul_right,inner_smul_right,inner_smul_right,ha,hb,mul_zero,mul_zero,
      zero_add,zero_add,mul_pow,mul_left_comm t]
    exact congrArg (fun w : ℝ => z^2*w) (div_mul_cancel₀ _ pos.ne')
  rintro ⟨s,q,sz,act,law⟩
  have nn : ∀ u, 0 ≤ Q v p s q u := fun u => (law u).symm ▸ sq_nonneg _
  have pn : 0 < Q v p s q n := by
    rw [law];exact sq_pos_of_ne_zero (inner_self_ne_zero.mpr nz)
  exact ⟨s,q,by omega,fun i h => ⟨(act i h).1.1,(act i h).2⟩,tracePos nn pn,nn⟩

def multiLoss {J : Type} [Fintype J] (v : ι → E) (p : ι → ι)
    (u : J → E) (i : ι) := ∑ j, loss v p (u j) i

theorem normalEstimate (stress : normalStress v r p a b n) (nz : n ≠ 0) :
    ∃ (s : Finset ι) (K : ℝ), s.card ≤ 5 ∧ (∀ i ∈ s, activeOnly v r p a b i) ∧ 0 < K ∧
      ∀ {J : Type} [Fintype J] (u : J → E) (ε : ℝ), (∀ i ∈ s, multiLoss v p u i ≤ ε) →
        ∑ j, (inner ℝ n (u j))^2 ≤ K*ε := by
  obtain ⟨s,q,sz,act,law⟩ := stress
  have pos : 0 < ∑ i ∈ s, q i := by
    have nn (i) (hi : i ∈ s) : 0 ≤ q i := (act i hi).2
    by_contra! non
    have zero := (Finset.sum_eq_zero_iff_of_nonneg nn).mp
      (le_antisymm non (Finset.sum_nonneg nn))
    have z : Q v p s q n = 0 := Finset.sum_eq_zero fun i hi => by rw [zero i hi,zero_mul]
    rw [law] at z
    exact inner_self_ne_zero.mpr nz (sq_eq_zero_iff.mp z)
  refine ⟨s,_,sz,fun i h => (act i h).1,pos,?_⟩
  intro J _ u ε bound
  simp_rw [← law]
  unfold Q
  rw [Finset.sum_comm,Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (bound i hi) (act i hi).2

theorem uniquePlane (stress : normalStress v r p a b n) (nz : n ≠ 0)
    {d e : E} (ok : ∀ i, activeOnly v r p a b i → loss v p d i + loss v p e i ≤ 0) :
    inner ℝ n d = 0 ∧ inner ℝ n e = 0 := by
  obtain ⟨s,K,_,act,_,ub⟩ := normalEstimate stress nz
  have h := ub ![d,e] 0 fun i hi => by
    simpa [multiLoss,Fin.sum_univ_two] using ok i (act i hi)
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,mul_zero] at h
  have hd := sq_nonneg (inner ℝ n d)
  have he := sq_nonneg (inner ℝ n e)
  constructor
  · exact sq_eq_zero_iff.mp (by linarith only [h,hd,he])
  exact sq_eq_zero_iff.mp (by linarith only [h,hd,he])

end V13.Orbit

#print axioms V13.Orbit.normalStress_iff
#print axioms V13.Orbit.normalEstimate
#print axioms V13.Orbit.uniquePlane
