import MovingClasses

/-!
# A sparse set of widths, with the best residue chosen separately at each width

Liuning Peng (@Magicalliuning), with OpenAI Codex.
-/

open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1
namespace Suffix303
noncomputable section
open scoped Classical

def slices (h C : ℕ) : Finset ℕ :=
  (Finset.range (2^Nat.log 2 (scale h))).filter (fun n =>
    ∃ q r : ℕ, r < q ∧ q ≤ 10^h ∧
      C*(failAP (n+(h+1)) q r).card ≤ (seenAP (n+(h+1)) q r).card)

/-- This count pays for all admissible moduli and residues simultaneously. -/
theorem scarce {m : ℕ} (hm : 0 < m) (miss : ∀ i, 1 ≤ i → a i ≠ m)
    (h C : ℕ) (hc : 10*tolerance (guardWidth m) ≤ C) :
    (slices h C).card ≤ rate (guardWidth m) * (h+2)^2 * 10^h := by
  refine le_trans ?_ (all_scales hm miss h)
  apply Finset.card_le_card
  intro n hn
  obtain ⟨small,q,r,rq,cap,low⟩ := Finset.mem_filter.mp hn
  refine Finset.mem_filter.mpr ⟨small,?_⟩
  by_contra many
  exact (uniform_charge rq cap many).not_ge ((Nat.mul_le_mul_right _ hc).trans low)

/-- At each scale a vanishing fraction of widths suffices, as long as
the multiple of (h+2)^2*10^h can be taken arbitrarily large. -/
theorem sparse_widths_iff : H2 ↔
    ∀ C B : ℕ, ∃ h : ℕ, B*(h+2)^2*10^h < (slices h C).card := by
  constructor
  · intro full C B
    let h := 2*B
    let j := Nat.log 2 (scale h)
    have all : slices h C = Finset.range (2^j) := by
      unfold slices
      apply Finset.filter_true_of_mem
      intro n _
      refine ⟨1,0,by decide,Nat.one_le_pow _ _ (by decide),?_⟩
      have empty : failAP (n+(h+1)) 1 0 = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨_,d,lo,_,nz,bad⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hx).1
        have r := Nat.mod_lt x (show 0 < 10^d by positivity)
        obtain ⟨_|i,hi,e⟩ := full _ nz
        · omega
        exact bad _ (r.trans_le lo) (Nat.mod_eq_of_lt r) (.inr ⟨i,e⟩)
      simp [empty]
    have wide : scale h < 2*2^j := by
      have v := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (scale h)
      rw [pow_succ'] at v
      exact v
    have l : 2*(B*(h+2)^2*10^h) ≤ scale h := by
      calc
        _ = (2*B)*((h+2)^2*10^h) := by ring
        _ ≤ (h+2)*((h+2)^2*10^h) := Nat.mul_le_mul_right _ (by unfold h;omega)
        _ = scale h := by unfold scale;ring
    refine ⟨h,?_⟩
    rw [all,Finset.card_range]
    omega
  · intro test
    by_contra h
    unfold H2 at h
    push Not at h
    obtain ⟨m,hm,miss⟩ := h
    obtain ⟨u,ok⟩ := test (10*tolerance (guardWidth m)) (rate (guardWidth m))
    exact ok.not_ge (scarce hm miss u _ le_rfl)
end
end Suffix303
#print axioms Suffix303.scarce
#print axioms Suffix303.sparse_widths_iff
