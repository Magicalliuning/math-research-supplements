import RowFamily
import VerifyMatching

/-! The least degree can tend to infinity while the normalized alternating
sum of counts stays one in absolute value. -/
namespace OMA.S_half_connected_spanning_subgraphs.Matching
open SimpleGraph Join Bundle Equiv Equiv.Perm Finset
open scoped Classical
variable {k n : ℕ} {G H : SimpleGraph (Fin n)}

def dense (π : Order k) := close (host (⊤ : SimpleGraph (V k))) (a k) (b k) π

lemma clique_lower {m : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f)
    (he : ∀ i j, i ≠ j → G.Adj (f i) (f j)) (i : Fin m) :
    m-1 ≤ G.degree (f i) := by
  let S := (univ : Finset (Fin m)).erase i
  have hsub : S.image f ⊆ G.neighborFinset (f i) := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact (mem_neighborFinset G _ _).mpr (he _ _ (mem_erase.mp hj).1.symm)
  have h := Finset.card_le_card hsub
  rw [card_image_of_injective _ hf,card_neighborFinset_eq_degree] at h
  simpa [S] using h

theorem degree_lower (π : Order k) (v : V k) : k-1 ≤ (dense π).degree v := by
  have inside {i j : V k} (hne : i ≠ j) (hr : row i = row j) : (dense π).Adj i j :=
    Or.inl (Or.inl ⟨hne,hr⟩)
  rcases row_cover v with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
  · exact le_trans (by omega : k-1 ≤ k+1-1) (clique_lower (G:=dense π) (a k) (arange k)
      (fun _ _ h => inside ((arange k).ne h) (by simp)) i)
  · exact clique_lower (G:=dense π) (b k) (brange k)
      (fun _ _ h => inside ((brange k).ne h) (by simp)) i
  · exact clique_lower (G:=dense π) (t k) (trange k)
      (fun _ _ h => inside ((trange k).ne h) (by simp)) i

theorem min_degree (π : Order k) : k-1 ≤ (dense π).minDegree :=
  (dense π).le_minDegree_of_forall_le_degree _ (degree_lower π)

theorem dense_center (hk : 0 < k) (z : ℤ) :
    (∑ π : Order k, ε π * ((connectingCount (dense π) : ℤ) - z)) =
      (-1:ℤ)^k * k.factorial := by
  unfold dense
  rw [centered hk (structured _).toPorts z,unit_index,one_mul]

theorem not_constant (hk : 0 < k) (W : SimpleGraph (V k)) (ρ : Order k) :
    ∃ π, connectingCount (close (host W) (a k) (b k) π) ≠
        connectingCount (close (host W) (a k) (b k) ρ) := by
  by_contra! h
  have he := centered hk (structured W).toPorts (connectingCount (close (host W) (a k) (b k) ρ))
  rw [unit_index,one_mul] at he
  have hz : (∑ π : Order k, ε π * ((connectingCount (close (host W) (a k) (b k) π) : ℤ) -
    connectingCount (close (host W) (a k) (b k) ρ))) = 0 := by
    exact Finset.sum_eq_zero (fun i _ => by rw [h i,sub_self,mul_zero])
  have hp : (k.factorial : ℤ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero k)
  exact (mul_ne_zero (pow_ne_zero _ (by decide : (-1:ℤ) ≠ 0)) hp) (he.symm.trans hz)

#print axioms min_degree
#print axioms dense_center
#print axioms not_constant
end OMA.S_half_connected_spanning_subgraphs.Matching
