import ThreeWeights

/-! Lift an arbitrary residue one bit at a time by choosing independent
neighborhoods of a common prescribed cardinality. -/
namespace OMA.S_half_connected_spanning_subgraphs.Tests
open SimpleGraph Finset Stars Colors Multi
open scoped Classical
variable {n b d j k : ℕ} {c : Fin n → Fin 3}

lemma split_word {x y m : ℕ} (h : x ≡ y [MOD m]) :
    x ≡ y [MOD m*2] ∨ x+m ≡ y [MOD m*2] := by
  obtain ⟨t,ht⟩ := Nat.modEq_iff_dvd.mp h
  obtain ⟨r,h0|h0⟩ : ∃ r : ℤ, t=2*r ∨ t=2*r+1 := ⟨t/2,by omega⟩
  · left
    rw [Nat.modEq_iff_dvd,ht,h0]
    exact ⟨r,by push_cast;ring⟩
  right
  rw [Nat.modEq_iff_dvd]
  refine ⟨r,?_⟩
  push_cast
  rw [← sub_sub,ht,h0]
  ring

lemma lift_one {x y u z : ℕ} (hu : Odd u)
    (h : x*u ≡ z [MOD 2^j]) (hxy : y ≡ x + 2^j [MOD 2^(j+1)]) :
    x*u ≡ z [MOD 2^(j+1)] ∨ y*u ≡ z [MOD 2^(j+1)] := by
  rw [pow_succ] at hxy ⊢
  rcases split_word h with he|he
  · exact .inl he
  right
  have hw : (2:ℕ)^j*u ≡ 2^j [MOD 2^j * 2] := by
    have h1 : u ≡ 1 [MOD 2] := by simpa [Nat.ModEq] using Nat.odd_iff.mp hu
    simpa only [mul_one] using h1.mul_left' (2^j)
  apply (hxy.mul_right u).trans
  rw [add_mul]
  exact (hw.add_left _).trans he

noncomputable def mass (c : Fin n → Fin 3) (T : Fans n k) := ∏ i, W c (T i)

lemma mass_cons (c : Fin n → Fin 3) (T : Fans n k) (S : Finset (Fin n)) :
    mass c (extend T S) = W c S * mass c T := by
  unfold mass
  rw [Fin.prod_univ_succ]
  simp only [extend,Fin.cons_zero,Fin.cons_succ]

def Fixed (T : Fans n k) (d : ℕ) := ∀ i, (T i).card=d

lemma fixed_cons {T : Fans n k} {S : Finset (Fin n)} (ht : Fixed T d) (hs : S.card=d) :
    Fixed (extend T S) d :=
  fun i => Fin.cases hs (fun j => ht j) i

theorem all_words (h : Wide c b) (hd : d ≤ b) (h4 : 4 ≤ d) (hk : 2*k ≤ d)
    (u z : ℕ) (hu : Odd u) :
    ∃ T : Fans n k, Fixed T d ∧ u * mass c T ≡ z [MOD 2^k] := by
  induction k generalizing u z with
  | zero =>
    exact ⟨fun _ => ∅,fun i => Fin.elim0 i,by rw [pow_zero];exact Nat.modEq_one⟩
  | succ j ih =>
    by_cases hz : 2 ∣ z
    · obtain ⟨z,rfl⟩ := hz
      obtain ⟨S,t,hs,hw,ht⟩ := twice_odd h hd h4
      obtain ⟨T,hT,hv⟩ := ih (by omega) (u*t) z (hu.mul ht)
      refine ⟨extend T S,fixed_cons hT hs,?_⟩
      rw [mass_cons,hw,show u*(2*t*mass c T)=2*(u*t*mass c T) by ring,pow_succ']
      exact hv.mul_left' 2

    obtain ⟨U,hU,hu'⟩ := one_part h hd
    have hi : Odd (W c U) := by
      have h2 : 2 ∣ (2:ℕ)^d := dvd_pow_self _ (by omega)
      exact Nat.odd_iff.mpr (by omega)
    obtain ⟨T,hT,hv⟩ := ih (by omega) (u*W c U) z (hu.mul hi)
    have he : W c U * (u * mass c T) ≡ z [MOD 2^j] := by
      rw [← mul_assoc,mul_comm _ u]
      exact hv
    have hodd : Odd (u * mass c T) := by
      by_cases hj : j=0
      · subst j
        simp [mass]
        exact hu
      have h2 := he.of_dvd (dvd_pow_self (2:ℕ) hj)
      by_contra hn
      have h0 : 2 ∣ u * mass c T := by rw [Nat.odd_iff] at hn;omega
      exact hz (Nat.modEq_zero_iff_dvd.mp (h2.symm.trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h0 _))))
    obtain ⟨V,hV,hw⟩ := load_step (j:=j) h hd (by omega)
    rcases lift_one hodd he (hw U hu') with h0|h0
    · refine ⟨extend T U,fixed_cons hT hU,?_⟩
      rw [mass_cons,mul_left_comm]
      exact h0
    refine ⟨extend T V,fixed_cons hT hV,?_⟩
    rw [mass_cons,mul_left_comm]
    exact h0

#print axioms split_word
#print axioms lift_one
#print axioms all_words
end OMA.S_half_connected_spanning_subgraphs.Tests
