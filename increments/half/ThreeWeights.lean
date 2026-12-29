import RepeatedTests
import FreeDigits

/-! Three different loads on a fixed-degree vertex. They give an odd
weight, twice an odd weight, or an increment with a chosen valuation. -/
namespace OMA.S_half_connected_spanning_subgraphs.Tests
open SimpleGraph Finset Stars Colors Multi
open scoped Classical
variable {n b d j : ℕ} {c : Fin n → Fin 3}

noncomputable def W (c : Fin n → Fin 3) := weight (Setoid.ker c)

theorem three_load (h : Wide c b) (x y z : ℕ) (hx : x ≤ b) (hy : y ≤ b) (hz : z ≤ b) :
    ∃ S : Finset (Fin n), S.card=x+y+z ∧ W c S + 3 = 2^x+2^y+2^z := by
  let m : Fin 3 → ℕ := Fin.cons x (Fin.cons y (fun _ : Fin 1 => z))
  have he : ∀ i, m i ≤ b := by
    intro i
    refine Fin.cases hx (fun j => ?_) i
    exact Fin.cases hy (fun _ => hz) j
  obtain ⟨S,hs,hu⟩ := design h m he
  rw [Fin.sum_univ_three] at hs hu
  exact ⟨S,hs,hu⟩

theorem one_part (h : Wide c b) (hd : d ≤ b) :
    ∃ S : Finset (Fin n), S.card=d ∧ W c S + 1 = 2^d := by
  obtain ⟨S,hs,he⟩ := three_load h d 0 0 hd (Nat.zero_le _) (Nat.zero_le _)
  rw [pow_zero] at he
  exact ⟨S,by omega,by omega⟩

theorem twice_odd (h : Wide c b) (hd : d ≤ b) (h4 : 4 ≤ d) :
    ∃ (S : Finset (Fin n)) (u : ℕ), S.card=d ∧ W c S = 2*u ∧ Odd u := by
  obtain ⟨S,hs,he⟩ := three_load h 2 (d-2) 0 (by omega) (by omega) (by omega)
  have hv : 4 ∣ (2:ℕ)^(d-2) := Nat.pow_dvd_pow 2 (show 2 ≤ d-2 by omega)
  obtain ⟨t,ht⟩ := hv
  rw [ht,pow_zero,show (2:ℕ)^2=4 by rfl] at he
  exact ⟨S,2*t+1,by omega,by omega,⟨t,rfl⟩⟩

theorem load_step (h : Wide c b) (hd : d ≤ b) (hj : 2*j+2 ≤ d) :
    ∃ V : Finset (Fin n), V.card=d ∧
      ∀ U : Finset (Fin n), W c U + 1 = 2^d →
        W c V ≡ W c U + 2^j [MOD 2^(j+1)] := by
  obtain ⟨V,hv,he⟩ := three_load h j 1 (d-j-1) (by omega) (by omega) (by omega)
  rw [pow_one] at he
  refine ⟨V,by omega,?_⟩
  intro U hu
  have h₁ : 2^(d-j-1) ≡ 0 [MOD 2^(j+1)] :=
    Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 2 (by omega))
  have h₂ : 2^d ≡ 0 [MOD 2^(j+1)] :=
    Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 2 (by omega))
  apply Nat.ModEq.add_right_cancel' 1
  rw [show W c V + 1=2^(d-j-1)+2^j by omega,show W c U+2^j+1=2^d+2^j by omega]
  exact (h₁.trans h₂.symm).add_right _

#print axioms three_load
#print axioms one_part
#print axioms twice_odd
#print axioms load_step
end OMA.S_half_connected_spanning_subgraphs.Tests
