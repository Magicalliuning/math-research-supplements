import LinearList
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section

def small (n : ℕ) := n=2 ∨ n=4
theorem scale_pos {n : ℕ} (h : small n) : 0 < (scaleN n:ℝ) := by
  rcases h with rfl|rfl <;> norm_num [scaleN,scale2,scale4]

set_option maxHeartbeats 1800000 in
theorem pow_exp {n : ℕ} (h : small n) (x y : Shape) :
    ipR x y^n = LS (chooseN n) (fun f => (f.2:ℝ)*power f.1 x*power f.1 y) := by
  rcases h with rfl|rfl
  · norm_num [chooseN,choose2,ipR,Fin.sum_univ_three,LS,power]
    ring
  · norm_num [chooseN,choose4,ipR,Fin.sum_univ_three,LS,power]
    ring

theorem keys_distinct {n : ℕ} (h : small n) : ((chooseN n).map Prod.fst).Nodup := by
  rcases h with rfl|rfl <;> decide +kernel

theorem keys_full {n : ℕ} (h : small n) {e : Powers} (he : total e=n) :
    e ∈ (chooseN n).map Prod.fst := by
  obtain ⟨a,b,c⟩ := e
  have h0 : n≤4 := by unfold small at h; omega
  have hall : ∀ i j k : Fin 5, i.val+j.val+k.val=n →
      (i.val,j.val,k.val) ∈ (chooseN n).map Prod.fst := by
    rcases h with rfl|rfl <;> decide +kernel
  simp only [total] at he
  exact hall ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ he
theorem delta_sum {l : List Coeff} {e : Powers} (hd : (l.map Prod.fst).Nodup)
    (h : e ∈ l.map Prod.fst) (f : Powers → ℝ) :
    LS l (fun t => f t.1 * (if t.1=e then 1 else 0)) = f e := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.map_cons,List.nodup_cons] at hd
    rw [List.map_cons,List.mem_cons] at h
    rw [LS_cons]
    rcases h with ha|ha
    · subst e
      have hh : LS l (fun t => f t.1 * (if t.1=a.1 then 1 else 0)) = LS l (fun _ => 0) := by
        refine LS_ext fun t ht => ?_
        have e : t.1≠a.1 := fun h => hd.1 (List.mem_map.mpr ⟨t,ht,h⟩)
        simp [e]
      rw [hh,LS0,if_pos rfl,mul_one,add_zero]
    · have he : a.1 ≠ e := fun h => hd.1 (h ▸ ha)
      rw [if_neg he,mul_zero,zero_add,ih hd.2 ha]

end
end Wave.SOS

#print axioms Wave.SOS.pow_exp
#print axioms Wave.SOS.keys_full
