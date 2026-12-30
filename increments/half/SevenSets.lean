import ParitySupports

/-! The seven nonempty binary combinations of three sets cannot all
appear among neighborhood supports and singletons. -/
namespace OMA.S_half_connected_spanning_subgraphs.Phase
open SimpleGraph Finset Bags Arrays
open scoped Classical
variable {n k : ℕ} {A B C : Finset (Fin n)}

def diff (A B : Finset (Fin n)) := (A∪B) \ (A∩B)

lemma self_cancel : ∀ x : V, x+x=0 := by decide +kernel
lemma nonzero_bit : ∀ x, bit x ≠ 0 := by decide +kernel

lemma diff_color (c : Fin n → Fin 3) (A B : Finset (Fin n)) :
    color c (diff A B)=color c A+color c B := by
  have hs : A∩B ⊆ A∪B := (inter_subset_left.trans subset_union_left)
  have h1 : color c (diff A B) + color c (A∩B) = color c (A∪B) :=
    sum_sdiff hs
  have h2 : color c (A∪B)+color c (A∩B) = color c A+color c B :=
    sum_union_inter
  rw [← h2,← h1,add_assoc,self_cancel,add_zero]

lemma plane : ∀ x y z : V,
    x ≠ 0 → y ≠ 0 → z ≠ 0 → x+y≠0 → x+z≠0 → y+z≠0 → (x+y)+z=0 := by
  decide +kernel

def tested (u : Bag n) (T : Finset (Fin n)) := u T≠0 ∨ T.card=1

def septet (u : Bag n) (A B C : Finset (Fin n)) :=
  tested u A ∧ tested u B ∧ tested u C ∧
  tested u (diff A B) ∧ tested u (diff A C) ∧ tested u (diff B C) ∧
  tested u (diff (diff A B) C)

theorem excludes_septet (u : Bag n) (c : Fin n → Fin 3) (h : avoidsZero u c) :
    ¬septet u A B C := by
  have ht (S : Finset (Fin n)) (hs : tested u S) : color c S≠0 := by
    rcases hs with ha|ha
    · exact h S ha
    obtain ⟨i,rfl⟩ := card_eq_one.mp ha
    simpa only [color,sum_singleton] using nonzero_bit (c i)
  rintro ⟨ha,hb,hc,hab,hac,hbc,habc⟩
  have h1 := ht _ hab
  have h2 := ht _ hac
  have h3 := ht _ hbc
  have h4 := ht _ habc
  rw [diff_color] at h1 h2 h3
  rw [diff_color,diff_color] at h4
  exact h4 (plane _ _ _ (ht _ ha) (ht _ hb) (ht _ hc) h1 h2 h3)

theorem zero_count (G : SimpleGraph (Fin n)) (U : Stars.Fans n k) (a : Fin n)
    (hz : ∀ c : Fin n → Fin 3, ¬valid c U) :
    3 ∣ connectingCount (Stars.attach G U) := by
  have he : signed G U a=0 := by
    rw [signed]
    exact sum_eq_zero (fun c _ => if_neg (hz c))
  have hh := fan_mod G U a
  rw [he,mul_zero,Int.modEq_zero_iff_dvd,normCount] at hh
  have ht := dvd_mul_of_dvd_right hh ((-1:ℤ)^(Stars.attach G U).edgeSet.ncard)
  rw [← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul] at ht
  exact_mod_cast ht

theorem triple_divides (G : SimpleGraph (Fin n)) (U : Stars.Fans n k) (a : Fin n)
    (h : septet (freq U) A B C) : 3 ∣ connectingCount (Stars.attach G U) := by
  apply zero_count G U a
  intro c hv
  exact excludes_septet _ c ((allowed_freq U (fun S => color c S ≠ 0)).mpr hv) h

theorem no_septet (G : SimpleGraph (Fin n)) (U : Stars.Fans n k) (a : Fin n)
    (h : septet (freq U) A B C) : ¬ IsHalfConnected (Stars.attach G U) := by
  intro hh
  obtain ⟨c,_,hv⟩ := valid_witness G U a hh
  exact excludes_septet _ c ((allowed_freq U (fun S => color c S ≠ 0)).mpr hv) h

theorem no_array (a : Fin n) (E : Pairs n) (u : Bag n) (he : loopless E)
    (h : septet u A B C) : 2*test E u ≠ (n.factorial:ℤ)*2^(E.card+edges u) := by
  intro hh
  obtain ⟨c,_,hv⟩ := (array_check a E u he rfl hh).2
  exact excludes_septet u c hv h

#print axioms diff_color
#print axioms excludes_septet
#print axioms zero_count
#print axioms triple_divides
#print axioms no_septet
#print axioms no_array
end OMA.S_half_connected_spanning_subgraphs.Phase
