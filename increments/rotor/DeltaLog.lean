import ExplicitLog

/-!
Uniform spatial control with the logarithm of the distance, via the
top and bottom parts of the same angular sum. Compare Ferudun §3.7.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorMode
open Finset RotorDual OMA.S_oeis_a402155

def sumPatch (d : Pt → ℕ) (S : Finset Pt) (m : ℤ) :=
  ∑ p ∈ S, angular m (d p) p

lemma short_rows (m : ℤ) (d : Pt → ℕ) (S : Finset Pt) {h : ℕ} (hh : 1 ≤ h)
    (height : ∀ p ∈ S, 1 ≤ p.2 ∧ p.2 ≤ h) :
    |sumPatch d S m| ≤ (2/Real.pi)*(1+Real.log (h:ℝ)) + 5196 := by
  let l := S.sup (fun p => (p.1-m).natAbs)
  let z (p : Pt) := if p ∈ S then d p else 0
  let A := rectangleSet m h l
  have sub : S ⊆ A := by
    intro p hp
    have d : (p.1-m).natAbs ≤ l := le_sup (f := fun p : Pt => (p.1-m).natAbs) hp
    have a := height p hp
    simp only [A,rectangleSet,mem_product,mem_Icc,mem_image]
    exact ⟨by omega,p.2.toNat,by omega,by omega⟩
  have row : |∑ p ∈ A, rowCell m (z p) p| ≤ (2/Real.pi)*(1+Real.log (h:ℝ)) := by
    unfold A rectangleSet
    rw [sum_product_right,sum_image]
    · exact rectangle m z hh l
    · intro i _ j _ e
      exact Int.ofNat_injective e
  have eq : ∑ p ∈ S, rowCell m (d p) p = ∑ p ∈ A, rowCell m (z p) p := by
    calc
      _ = ∑ p ∈ S, rowCell m (z p) p := sum_congr rfl (fun p hp => by rw [show z p=d p from if_pos hp])
      _ = _ := sum_subset sub (fun p _ no => by rw [show z p=0 from if_neg no,row_zero])
  have dif := (abs_sum_le_sum_abs
      (fun p => rowCell m (d p) p - angular m (d p) p) S).trans
      (model_error m d S (fun p hp => (height p hp).1))
  rw [sum_sub_distrib,eq] at dif
  unfold sumPatch
  rw [abs_le] at row dif ⊢
  constructor <;> linarith only [row,dif]

lemma far_change (m : ℤ) (d : Pt → ℕ) (S : Finset Pt) {h : ℕ} (hh : 4 ≤ h)
    (height : ∀ p ∈ S, (h:ℤ) < p.2) :
    |sumPatch d S (m-1) - sumPatch d S m| ≤ 20500/(h:ℝ) := by
  unfold sumPatch
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [show (20500:ℝ) = 10 * 2050 by norm_num]
  refine shell_tail m _ (by norm_num) S h (by omega) ?_
  intro p hp
  have a := height p hp
  have b : h ≤ rad m p := by simp only [rad];omega
  exact ⟨by omega,b,adjacent_far m _ _ (by omega) (hh.trans b)⟩

lemma walk_steps (F : ℤ → ℝ) (C : ℝ) (h : ∀ i, |F (i-1)-F i| ≤ C) (j : ℤ) (t : ℕ) :
    |F (j+t) - F j| ≤ (t:ℝ)*C := by
  induction t with
  | zero => simp
  | succ t ih =>
    have a := h (j+t+1)
    rw [add_sub_cancel_right,abs_sub_comm] at a
    rw [Nat.cast_succ,Nat.cast_succ,← add_assoc]
    exact (abs_sub_le _ (F (j+t)) _).trans ((add_le_add a ih).trans (by exact le_of_eq (by ring)))

lemma decay_block (m j : ℤ) (d : Pt → ℕ) (S : Finset Pt) {h : ℕ} (hh : 4 ≤ h)
    (height : ∀ p ∈ S, (h:ℤ) < p.2) (dist : (m-j).natAbs ≤ h) :
    |sumPatch d S m - sumPatch d S j| ≤ 20500 := by
  have p : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have walk (a b : ℤ) (ab : a ≤ b) (hle : (b-a).toNat ≤ h) :
      |sumPatch d S b - sumPatch d S a| ≤ 20500 := by
    have v := walk_steps (sumPatch d S) _ (fun i => far_change i d S hh height) a (b-a).toNat
    rw [show a+((b-a).toNat:ℤ)=b by omega] at v
    exact v.trans ((mul_le_mul_of_nonneg_right (show ((b-a).toNat:ℝ) ≤ h by exact_mod_cast hle)
      (by positivity)).trans_eq (by field_simp))
  rcases le_total j m with a|a
  · exact walk _ _ a (by omega)
  · rw [abs_sub_comm];exact walk _ _ a (by omega)

def err (n : ℕ) (m : ℤ) := (c n m:ℝ)-n*q m

/-- The same inequality applies to all prefixes and all pairs, even if
the observation sites move as the number of walkers changes. -/
theorem spatial (n : ℕ) (m j : ℤ) (h : ℕ) (hd : (m-j).natAbs ≤ h) :
    |err n m - err n j| ≤ (4/Real.pi)*(1+Real.log ((h:ℝ)+4)) + 25031734 := by
  let H := h+4
  obtain ⟨R,hR⟩ := large n
  let S := (faces R).filter (fun p => 1 ≤ p.2)
  let A := S.filter (fun p => p.2 ≤ (H:ℤ))
  let B := S.filter (fun p => ¬p.2 ≤ (H:ℤ))
  have cut (i : ℤ) : mode n i = sumPatch (U n) A i + sumPatch (U n) B i := by
    rw [sum_mode (hR R le_rfl)]
    have eq : sumPatch (U n) A i + sumPatch (U n) B i = sumPatch (U n) S i :=
      sum_filter_add_sum_filter_not _ _ _
    rw [eq]
    symm
    apply sum_subset (filter_subset _ _)
    intro p hp no
    have z : U n p = 0 := if_neg (fun h => no (mem_filter.mpr ⟨hp,h⟩))
    rw [z];exact (empty_phase _ _).1
  have a (i : ℤ) := short_rows i (U n) A (show 1 ≤ H by unfold H;omega) (fun _ hp =>
    ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩)
  have u := a m
  have v := a j
  have w := decay_block m j (U n) B (show 4 ≤ H by unfold H;omega)
    (fun _ hp => lt_of_not_ge (mem_filter.mp hp).2) (by unfold H;omega)
  have x := uniform n m
  have y := uniform n j
  rw [cut] at x y
  rw [show (H:ℝ)=(h:ℝ)+4 by unfold H;push_cast;rfl] at u v
  unfold err
  rw [abs_le] at u v w x y ⊢
  rw [show (4:ℝ)/Real.pi=2*(2/Real.pi) by ring]
  constructor <;> linarith only [u,v,w,x,y]

end RotorMode
end
#print axioms RotorMode.spatial
