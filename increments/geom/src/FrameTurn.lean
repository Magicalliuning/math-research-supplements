import SphereLaw

/- A two-row real rotation preserves the Parseval identity. It moves a
specified norm square through the whole interval between the two old values. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace SimplexCone

variable {m n : ℕ}

def Frame (w : Vec n) (v : Fin n → H m) : Prop :=
  (∀ i, ‖v i‖^2 = w i) ∧ ∀ x : H m, ∑ i, ‖inner ℂ x (v i)‖^2 = ‖x‖^2

lemma turn_energy {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (x y : Y) (c s : ℝ) (he : c^2+s^2=1) :
    ‖c • x + s • y‖^2 + ‖s • x - c • y‖^2 = ‖x‖^2+‖y‖^2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  calc
    _ = (c^2+s^2)*(‖x‖^2+‖y‖^2) := by ring
    _ = _ := by rw [he, one_mul]

lemma inner_real (x y : H m) (t : ℝ) : inner ℂ x (t • y) = t • inner ℂ x y := by
  simpa only [Complex.real_smul, Complex.coe_smul, RCLike.ofReal_eq_complex_ofReal] using
    (inner_smul_real_right (𝕜 := ℂ) x y t)

lemma turn_pair (x y : H m) (a b : ℝ) (h : ‖y‖^2 ≤ a) (g : a ≤ ‖x‖^2)
    (hs : a+b = ‖x‖^2+‖y‖^2) :
    ∃ v w : H m, ‖v‖^2 = a ∧ ‖w‖^2 = b ∧
      ∀ z, ‖inner ℂ z v‖^2 + ‖inner ℂ z w‖^2 =
        ‖inner ℂ z x‖^2 + ‖inner ℂ z y‖^2 := by
  let f := fun t : ℝ => ‖t • x + Real.sqrt (1-t^2) • y‖^2
  have hc : Continuous f := by unfold f; fun_prop
  have ha : a ∈ Icc (f 0) (f 1) := by simpa [f, mem_Icc] using And.intro h g
  obtain ⟨c,hc',hv⟩ := intermediate_value_Icc zero_le_one hc.continuousOn ha
  let s := Real.sqrt (1-c^2)
  have he : c^2+s^2=1 := by
    rw [show s^2 = 1-c^2 from Real.sq_sqrt (by nlinarith [hc'.1,hc'.2])]
    ring
  refine ⟨c • x + s • y, s • x - c • y, hv, ?_, ?_⟩
  · have ht := turn_energy x y c s he
    change ‖c • x + s • y‖^2 = a at hv
    linarith only [ht,hv,hs]
  · intro z
    rw [inner_add_right, inner_sub_right, inner_real, inner_real, inner_real, inner_real]
    exact turn_energy (inner ℂ z x) (inner ℂ z y) c s he

def changePair {X : Type} (v : Fin n → X) (i j : Fin n) (x y : X) : Fin n → X :=
  fun t => if t = i then x else if t = j then y else v t

lemma sum_pair (f g : Vec n) (i j : Fin n) (hij : i ≠ j)
    (he : f i + f j = g i + g j) (h : ∀ t, t ≠ i → t ≠ j → f t = g t) :
    ∑ t, f t = ∑ t, g t := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ i),
    ← Finset.add_sum_erase _ g (Finset.mem_univ i), ← Finset.add_sum_erase _ f hj,
    ← Finset.add_sum_erase _ g hj, ← add_assoc, ← add_assoc, he]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  exact h t (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1 (Finset.mem_erase.mp ht).1

lemma turn_frame {w : Vec n} {v : Fin n → H m} {i j : Fin n} (hij : i ≠ j)
    {a b : ℝ} (hv : Frame (changePair w i j a b) v)
    (ha : w i ≤ a) (hb : b ≤ w i) (hs : w i + w j = a+b) :
    ∃ z : Fin n → H m, Frame w z := by
  have hi : ‖v i‖^2 = a := by simpa [changePair] using hv.1 i
  have hj : ‖v j‖^2 = b := by simpa [changePair,hij.symm] using hv.1 j
  obtain ⟨x,y,hx,hy,he⟩ := turn_pair (v i) (v j) (w i) (w j)
    (hj.trans_le hb) (ha.trans_eq hi.symm) (by rw [hi,hj,hs])
  refine ⟨changePair v i j x y, ?_, ?_⟩
  · intro t
    by_cases ht : t = i
    · subst t; simpa [changePair] using hx
    by_cases hu : t = j
    · subst t; simpa [changePair,ht] using hy
    simpa [changePair,ht,hu] using hv.1 t
  · intro z
    rw [← hv.2 z]
    apply sum_pair _ _ i j hij
    · simpa [changePair, hij.symm] using he z
    · intro t ht hu
      simp [changePair,ht,hu]

end SimplexCone
