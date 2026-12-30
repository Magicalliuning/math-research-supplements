import FlatTest

/-! At most three quarters of every binary subspace can be occupied by
the distinct incidence vectors among a single selection of tests. -/
namespace OMA.S_half_connected_spanning_subgraphs.Phase
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B C : Finset (Fin n)}
variable {M T : Finset (Finset (Fin n))}

lemma diff_again (A B : Finset (Fin n)) : diff A (diff A B)=B := by
  ext x
  simp only [diff,mem_sdiff,mem_union,mem_inter]
  tauto

def fiber (M : Finset (Finset (Fin n))) (z : Labels n) (a : V) :=
  M.filter fun S => combine z S=a

lemma largest (hm : ∀ A∈M, ∀ B∈M,diff A B∈M) (z : Labels n) (a : V) :
    (fiber M z a).card ≤ (fiber M z 0).card := by
  by_cases h : (fiber M z a).Nonempty
  · obtain ⟨S,hS⟩ := h
    have h0 := mem_filter.mp hS
    have hj : Function.Injective (diff S) :=
      Function.LeftInverse.injective (fun T => diff_again S T)
    have hs : (fiber M z a).image (diff S) ⊆ fiber M z 0 := by
      intro A ha
      obtain ⟨T,hT,rfl⟩ := mem_image.mp ha
      have h1 := mem_filter.mp hT
      refine mem_filter.mpr ⟨hm _ h0.1 _ h1.1,?_⟩
      rw [combine_diff,h0.2,h1.2,self_cancel]
    rw [← card_image_of_injective _ hj]
    exact card_le_card hs
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  exact Nat.zero_le _

theorem density (hm : ∀ A∈M, ∀ B∈M,diff A B∈M) (z : Labels n)
    (ht : ∀ A∈T,combine z A≠0) : 4*(M∩T).card ≤ 3*M.card := by
  have he : ∑ a : V,(fiber M z a).card=M.card := by
    have h := sum_fiberwise M (combine z) (fun _ => (1:ℕ))
    simpa only [fiber,sum_const,smul_eq_mul,mul_one] using h
  have hh := sum_le_sum (s:=univ) (fun a _ => largest hm z a)
  rw [he,sum_const,card_univ,show Fintype.card V=4 by decide,smul_eq_mul] at hh
  have hd : Disjoint (M∩T) (fiber M z 0) := by
    exact Finset.disjoint_left.mpr (fun A hA hB => ht A (mem_inter.mp hA).2 (mem_filter.mp hB).2)
  have hs : (M∩T) ∪ fiber M z 0 ⊆ M :=
    union_subset inter_subset_left (filter_subset _ _)
  have hu := card_le_card hs
  rw [card_union_of_disjoint hd] at hu
  omega

theorem test_density (hn : 2≤n) (hc : ¬3 ∣ connectingCount G)
    (p : Rule n) (hm : ∀ A∈M, ∀ B∈M,diff A B∈M) :
    4*(M∩univ.image (testSet G p)).card ≤ 3*M.card := by
  obtain ⟨z,hz⟩ := all_choices hn hc p
  apply density hm z
  intro A hA
  obtain ⟨i,_,rfl⟩ := mem_image.mp hA
  exact hz i

theorem neighborhood_density (hn : 2≤n) (hg : IsHalfConnected G)
    (hm : ∀ A∈M, ∀ B∈M,diff A B∈M) :
    4*(M∩univ.image (fun i => G.neighborFinset i)).card ≤ 3*M.card := by
  obtain ⟨z,hz⟩ := open_neighborhoods hn hg
  apply density hm z
  intro A hA
  obtain ⟨i,_,rfl⟩ := mem_image.mp hA
  exact hz i

theorem support_density {k : ℕ} (a : Fin n) (U : Stars.Fans n k)
    (hg : IsHalfConnected (Stars.attach G U)) (hm : ∀ A∈M, ∀ B∈M,diff A B∈M) :
    4*(M∩(univ.image U ∪ univ.image (fun i : Fin n => ({i} : Finset (Fin n))))).card ≤
      3*M.card := by
  obtain ⟨c,_,hv⟩ := valid_witness G U a hg
  apply density hm (fun i => bit (c i))
  intro A hA
  rcases mem_union.mp hA with h|h
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact hv i
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  simpa only [combine,sum_singleton] using nonzero_bit (c i)

#print axioms density
#print axioms test_density
#print axioms neighborhood_density
#print axioms support_density
end OMA.S_half_connected_spanning_subgraphs.Phase
