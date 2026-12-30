import ProductKernel
import ExposedBound
import TailSplit
/-! The negative subspace of a block-positive matrix contains no
nonzero product. Use the bipartite product kernel bound to cut the
negative spectral tail at the fourth entry for two qutrits. -/
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
namespace Qutrit.Segre

theorem index_bound {m n : ℕ} {L : Type} [Fintype L] (hm : 0 < m) (hn : 0 < n)
    (v : L → Slots m n → ℂ) (w : L → ℝ)
    (hfull : ∀ z : Slots m n → ℂ, z ≠ 0 → ∃ i, (star (v i) ⬝ᵥ z) ≠ 0)
    (hb : ∀ (a : Fin m → ℂ) (b : Fin n → ℂ),
      0 ≤ ∑ i, w i * Complex.normSq (star (v i) ⬝ᵥ ZeroTest.ket a b)) :
    m+n-1 ≤ Fintype.card {i : L // 0 ≤ w i} := by
  by_contra! hsmall
  obtain ⟨a,b,ha,hb',h⟩ := product_kernel hm hn hsmall
    (fun i : {j : L // 0 ≤ w j} => star (v i.val))
  let z := ZeroTest.ket a b
  have hz : z ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hb'
    exact fun he => mul_ne_zero hi hj (congrFun he (i,j))
  have hzero (i : L) (hi : 0 ≤ w i) : star (v i) ⬝ᵥ z = 0 := h ⟨i,hi⟩
  have hnon (i : L) : w i * Complex.normSq (star (v i) ⬝ᵥ z) ≤ 0 := by
    rcases le_total 0 (w i) with hi|hi
    · rw [hzero i hi,Complex.normSq_zero,mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hi (Complex.normSq_nonneg _)
  obtain ⟨k,hk⟩ := hfull z hz
  have hk' : w k < 0 := lt_of_not_ge fun h0 => hk (hzero k h0)
  have hp : 0 < Complex.normSq (star (v k) ⬝ᵥ z) := Complex.normSq_pos.mpr hk
  exact (hb a b).not_gt (Finset.sum_neg' (fun i _ => hnon i)
    ⟨k,Finset.mem_univ _,mul_neg_of_neg_of_pos hk' hp⟩)

theorem fifth {V : Frame} {w : Spec} (hv : Unitary V) (ho : Monotone w)
    (hb : Block V w) : 0 ≤ w 4 := by
  have hfull : ∀ z : Ket, z ≠ 0 → ∃ i, (star (V.col i) ⬝ᵥ z) ≠ 0 := by
    intro z hz
    by_contra! h
    have he : Vᴴ *ᵥ z = 0 := by
      funext i
      change Vᴴ.row i ⬝ᵥ z = 0
      exact h i
    have hh := congrArg (fun t => V *ᵥ t) he
    simp only [mulVec_mulVec,hv.2,one_mulVec,mulVec_zero] at hh
    exact hz hh
  have hn := index_bound (m:=3) (n:=3) (by decide) (by decide) V.col w hfull hb
  by_contra! he
  have hi (i : {i : Fin 9 // 0 ≤ w i}) : 4 < i.val.val := by
    have hh : (4 : Fin 9) < i.val :=
      lt_of_not_ge fun hle => i.property.not_gt ((ho hle).trans_lt he)
    exact hh
  let f : {i : Fin 9 // 0 ≤ w i} → Fin 4 := fun i => ⟨i.val.val-5,by omega⟩
  have hf : Function.Injective f := by
    intro i j h
    have hh := congrArg Fin.val h
    change i.val.val-5 = j.val.val-5 at hh
    apply Subtype.ext
    apply Fin.ext
    have ha := hi i
    have hb' := hi j
    omega
  have hh := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin] at hh
  omega

theorem strict_fifth {V : Frame} {w : Spec} (hv : Unitary V) (ho : Monotone w)
    (hb : StrictBlock V w) : 0 < w 4 := by
  obtain ⟨r,hr,hb⟩ := hb
  have hh := fifth hv (w:=fun i => w i-r) (fun _ _ hij => sub_le_sub (ho hij) le_rfl) hb
  exact hr.trans_le (sub_nonneg.mp hh)

theorem loss_pair {V : Frame} {w : Spec} (hv : Unitary V) (ho : Monotone w)
    (hb : Block V w) : TailSix.loss w = negPart w 2 + negPart w 3 := by
  have h0 := fifth hv ho hb
  have he (i : Fin 9) (hi : 4 ≤ i) : negPart w i = 0 :=
    max_eq_left (neg_nonpos.mpr (h0.trans (ho hi)))
  have hh (i : Fin 9) : TailSix.tail w i = (if i = 2 then negPart w 2 else 0)
      + (if i = 3 then negPart w 3 else 0) := by
    fin_cases i <;> norm_num [TailSix.tail,Fin.ext_iff] <;> first | rfl | exact he _ (by decide)
  rw [TailSix.loss_sum]
  simp [hh,Finset.sum_add_distrib]

#print axioms index_bound
#print axioms fifth
#print axioms strict_fifth
#print axioms loss_pair
end Qutrit.Segre
