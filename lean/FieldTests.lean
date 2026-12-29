import LowTest
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section

def nrF (f : RF) : RF := fun x => ipR x x * f x
def realGroup (k : ℕ) (X Q : Op) : List RF :=
  let base := usableLow.map (lowR k X Q)
  if k=5 then base else base.map nrF ++ usableHigh.map (highR X Q)
theorem group_cast (k : ℕ) (X Q : Op) (b : Z3) :
    (fieldTests k (den k) (cut k) b).map (valF X Q) =
      (realGroup k X Q).map (fun f => f (lift3 b)) := by
  unfold fieldTests realGroup
  dsimp only
  split <;> simp only [List.map_append,List.map_map,Function.comp_def,low_cast,high_cast,val_times,
     nrF,show dotZ b b=dot3 b b from rfl,cast_dot]
theorem group_hom (k : ℕ) (X Q : Op) :
    ∀ f ∈ realGroup k X Q, Hom (fieldN k) f := by
  intro f hf
  unfold realGroup at hf
  unfold fieldN
  dsimp only at hf
  by_cases he : k=5
  · rw [if_pos he] at hf ⊢
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hf
    exact low_hom k X Q t
  rw [if_neg he] at hf ⊢
  rcases List.mem_append.mp hf with h|h
  · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hg
    exact Hom.norm.mul (low_hom k X Q t)
  · obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
    exact high_hom X Q t
theorem group_pos {k : ℕ} {X Q : Op} {a : Shape} (h : EdgeTest k X Q a) :
    ∀ f ∈ realGroup k X Q, 0 ≤ f a := by
  intro f hf
  unfold realGroup at hf
  dsimp only at hf
  split at hf
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hf
    exact low_pos h t (List.mem_filter.mp ht).2
  rcases List.mem_append.mp hf with hf|hf
  · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hg
    exact mul_nonneg (ip_nn _) (low_pos h t (List.mem_filter.mp ht).2)
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hf
    exact high_pos h t (List.mem_filter.mp ht).2

def normR (k : ℕ) (a : Shape) := if k=5 then ipR a a else ipR a a * ipR a a
theorem normR_hom (k : ℕ) : Hom (fieldN k) (normR k) := by
  unfold fieldN normR
  by_cases h : k=5
  · simp only [h,if_true]
    exact Hom.norm
  simp only [if_neg h]
  exact Hom.norm.mul Hom.norm
theorem normWeight_cast (k : ℕ) (b : Z3) : (normWeight k b:ℝ)=normR k (lift3 b) := by
  unfold normWeight normR
  split <;> simp only [Int.cast_mul,show dotZ b b=dot3 b b from rfl,cast_dot]
theorem normR_one (k : ℕ) {a : Shape} (h : ShapeOK a) : normR k a=1 := by
  have e : ipR a a=1 := by simpa only [ipR,sq] using h.norm
  simp [normR,e]
theorem fieldN_small (k : ℕ) : fieldN k=2 ∨ fieldN k=4 := by unfold fieldN; split <;> simp

end
end Wave.SOS

#print axioms Wave.SOS.group_cast
#print axioms Wave.SOS.group_pos
#print axioms Wave.SOS.group_hom
