import Estimate
namespace Block
open Shadow Lens
noncomputable section

variable {k i m j lo hi : ℕ} {z : ℤ} {X : ℝ}
  {V : ℕ → List ℤ} {G : ℕ → Gram} {q : ℤ}

def state (j i : ℕ) := 2*i + if j ≤ i then 1 else 0
def mode (j i : ℕ) := if i+1<j then 0 else if i+1=j then 1 else 2

theorem legal (l : lo ≤ j) (r : j ≤ hi) (i : ℕ) :
    allowed lo hi i (mode j i) = true ∧ mode j i < 3 ∧
    source i (mode j i) = state j i ∧ dest i (mode j i) = state j (i+1) ∧
    (mode j i = 1 → j = i+1) := by
  unfold mode
  split
  · simp [allowed,source,dest,state,show ¬ j ≤ i by omega,show ¬ j ≤ i+1 by omega];omega
  split
  · simp [allowed,source,dest,state,show ¬ j ≤ i by omega,show j ≤ i+1 by omega]
    omega
  · simp [allowed,source,dest,state,show j ≤ i by omega,show j ≤ i+1 by omega];omega

theorem printedEdge (pass : printed k z lo hi q V G = true)
    (li : i<14) (lj : lo≤j) (rj : j≤hi) :
    check (residual k i z (decide (mode j i = 1)) (V (state j i)) (V (state j (i+1)))
      (G (3*i+mode j i))) = true := by
  obtain ⟨a,b,c,d,_⟩ := legal lj rj i
  rw [printed,Bool.and_eq_true,List.all_eq_true] at pass
  have e := pass.2 (3*i+mode j i) (List.mem_range.mpr (by omega))
  have r : (3*i+mode j i)%3=mode j i := by omega
  have u : (3*i+mode j i)/3=i := by omega
  simpa only [oneCheck,r,u,a,if_true,c,d] using e

def charge (p : ℕ → P) (z : ℤ) (X : ℝ) (i : ℕ) :=
  Shadow.turn O (p i) (p (i+1)) * (linear z (p i)+linear z (p (i+1))+X)

def feasible (p : ℕ → P) (k n : ℕ) (X : ℝ) :=
  ∀ i, i<n → Side k i (p i).x (p i).y (p (i+1)).x (p (i+1)).y X

theorem rootValue (a b t : ℝ) (q : ℤ) :
    value [q] a b t = (q:ℝ)*1000000000000 := by
  simp only [value,basis,layer,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    form,Int.cast_zero,add_zero]
  ring

theorem cascade (w : HasBook k z lo hi) (p : ℕ → P)
    (start : p 0=rootV) (last : p 14=rootV)
    (lj : lo≤j) (rj : j≤hi) (pos : 0<j) (endj : j<14)
    (hit : X=linear z (p j)) (ok : feasible p k 14 X)
    (nonneg : 0 ≤ ∑ i ∈ Finset.range 14, charge p z X i) : False := by
  obtain ⟨q,V,G,h⟩ := w
  let F (i : ℕ) := 3 * value (V (state j i)) (p i).x (p i).y (1000*X)
  have step (i : ℕ) (hi' : i<14) :
      units*charge p z X i ≤ (F i-F (i+1)) + reserved := by
    rw [show F i-F (i+1) = 3*(value (V (state j i)) (p i).x (p i).y (1000*X)
        - value (V (state j (i+1))) (p (i+1)).x (p (i+1)).y (1000*X)) by unfold F;ring]
    apply localStep _ _ (fun e => e.symm ▸ start) _ _ (ok i hi') (printedEdge h hi' lj rj)
    · intro e;subst i;exact last
    · intro t
      rw [decide_eq_true_eq] at t
      exact (legal lj rj i).2.2.2.2 t ▸ hit
  have total := Finset.sum_le_sum (s:=Finset.range 14) (fun i u => step i (Finset.mem_range.mp u))
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_range_sub',
    Finset.sum_const,Finset.card_range,nsmul_eq_mul] at total
  have hz := mul_nonneg (show 0 ≤ units by norm_num [units,W,Q]) nonneg
  simp only [printed,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨neg,zr⟩,fin⟩,_⟩ := h
  have e : F 0 = 3*((q:ℝ)*1000000000000) := by
    rw [show F 0 = 3 * value (V 0) (p 0).x (p 0).y (1000*X) by simp [F,state,Nat.not_le.mpr pos],
      zr,rootValue]
  have f : F 14=0 := by
    have d : state j 14 = 29 := by simp [state,endj.le]
    simp [F,d,fin,value,form]
  have qq : (q:ℝ) < -7000000000000000 := by exact_mod_cast neg
  rw [e,f] at total
  norm_num [reserved] at total
  linarith only [qq,hz,total]

end
end Block
