import YangMillsTransferWells

/-! The two-well noise example has uniform local row overlap even after an
arbitrary positive future tilt. Its relative Rayleigh obstruction persists
when one lattice time step has length 1/(d+1). -/
namespace YangMillsTransferWells
open Filter
open scoped BigOperators Topology
noncomputable section

private def entry (x y : Bool) : ℝ := if x = y then 3/4 else 1/4

theorem adjacent_noise {d : ℕ} (U W V : Cube d) (i : Fin (d+1))
    (h : ∀ j, j ≠ i → U j = W j) : noise U V ≤ 3 * noise W V := by
  classical
  let F (X : Cube d) (j : Fin (d+1)) := entry (X j) (V j)
  have he : (∏ j ∈ Finset.univ.erase i, F U j) = ∏ j ∈ Finset.univ.erase i, F W j := by
    apply Finset.prod_congr rfl
    intro j hj
    exact congrArg (fun x => entry x (V j)) (h j (Finset.mem_erase.mp hj).1)
  have hn : 0 ≤ ∏ j ∈ Finset.univ.erase i, F W j := Finset.prod_nonneg fun j _ => by
    dsimp [F,entry]
    split <;> norm_num
  have hi : F U i ≤ 3 * F W i := by
    dsimp [F,entry]
    split <;> split <;> norm_num
  change (∏ j, F U j) ≤ 3 * (∏ j, F W j)
  rw [← Finset.prod_erase_mul Finset.univ (F U) (Finset.mem_univ i),
      ← Finset.prod_erase_mul Finset.univ (F W) (Finset.mem_univ i), he, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hi hn

def total {d : ℕ} (J : Cube d → ℝ) (U : Cube d) := ∑ V, noise U V * J V

theorem adjacent_normalized {d : ℕ} (U W V : Cube d) (i : Fin (d+1))
    (h : ∀ j, j ≠ i → U j = W j) (J : Cube d → ℝ) (hn : ∀ Y, 0 ≤ J Y)
    (hz : ∀ Y, 0 < total J Y) :
    noise U V * J V / total J U ≤ 9 * (noise W V * J V / total J W) := by
  have h1 : noise U V * J V ≤ 3 * (noise W V * J V) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (adjacent_noise U W V i h) (hn V)
  have h2 : total J W ≤ 3 * total J U := by
    unfold total
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun Y _ => by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (adjacent_noise W U Y i (fun j hj => (h j hj).symm)) (hn Y)
  have nn : 0 ≤ noise W V := Finset.prod_nonneg fun j _ => by split <;> norm_num
  rw [← mul_div_assoc, div_le_div_iff₀ (hz U) (hz W)]
  calc
    _ ≤ (3*(noise W V * J V)) * (3*total J U) :=
      mul_le_mul h1 h2 (hz W).le (mul_nonneg (by norm_num) (mul_nonneg nn (hn V)))
    _ = _ := by ring

theorem eigenvalue_upper {d : ℕ} {r : ℝ} (ψ : Cube d → ℝ) (hp : ∀ x, 0 < ψ x)
    (he : ∀ x, ∑ y, k x y * ψ y = r*ψ x) : r ≤ stay d + 2*cross d := by
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ ψ Finset.univ_nonempty
  apply le_of_mul_le_mul_right (show r * ψ x ≤ (stay d + 2*cross d)*ψ x from ?_) (hp x)
  rw [← he]
  calc
    _ ≤ ∑ y, k x y * ψ x := Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (hx y (Finset.mem_univ _)) (k_pos ..).le
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (row_upper x) (hp _).le

theorem relative_lower {d : ℕ} {r q : ℝ} (hq : 0 ≤ q) (ψ : Cube d → ℝ) (hp : ∀ x, 0 < ψ x)
    (he : ∀ x, ∑ y, k x y * ψ y = r*ψ x)
    (hb : ∀ f : Cube d → ℝ, ∑ x, f x * ψ x = 0 →
      (∑ x, f x * (∑ y, f y * k x y)) ≤ q * r * (∑ x, f x^2)) :
    (stay d - cross d) / (stay d + 2*cross d) ≤ q := by
  obtain ⟨f,hf,hn,ht⟩ := centered_trial ψ hp
  have h := le_of_mul_le_mul_right (ht.trans (hb f hf)) hn
  have hs : 0 < stay d + 2*cross d := by dsimp [stay,cross]; positivity
  exact (div_le_iff₀ hs).mpr (h.trans (mul_le_mul_of_nonneg_left (eigenvalue_upper ψ hp he) hq))

end
end YangMillsTransferWells
