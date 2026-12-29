import Sharp
open Matrix Zeta2
open scoped ComplexOrder
namespace Wave
noncomputable section

/- A change of normalisation cannot affect either cone. The equivalence
   with a single full unitary orbit uses transitivity on fixed-rank projections. -/
def Density (A : Op) := A.PosSemidef ∧ A.trace = 1
def Absolutely (C : Op → Prop) (A : Op) :=
  ∀ U : Op, Uᴴ*U=1 → C (U*A*Uᴴ)
def rayState (p : ℕ) (t : ℝ) (P : Op) : Op :=
  (9+(p:ℝ)*t)⁻¹ • (1 + t • P)
def IsProjection (p : ℕ) (P : Op) := P.IsHermitian ∧ P*P=P ∧ P.rank=p
def canonical (p : ℕ) : Op :=
  diagonal fun i : Idx => if 3*i.1.val+i.2.val < p then (1:ℂ) else 0
def raySpectrum (p : ℕ) (t : ℝ) := rayState p t (canonical p)

theorem canonical_projection {p : ℕ} (h : p=4 ∨ p=5 ∨ p=6) :
    IsProjection p (canonical p) := by
  have hh : (canonical p).IsHermitian := by
    ext i j
    by_cases e : i=j
    · subst j
      simp [canonical,apply_ite star]
    · simp [canonical,e,Ne.symm e]
  have hi : canonical p * canonical p = canonical p := by
    rw [canonical,Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp
  refine ⟨hh,hi,?_⟩
  suffices he : (canonical p).trace = (p:ℂ) by exact_mod_cast (trace_rank hh hi).symm.trans he
  rcases h with rfl|rfl|rfl <;>
    simp only [canonical,trace_diagonal,Fintype.sum_prod_type,Fin.sum_univ_three] <;> norm_num

theorem spectrum_diagonal (p : ℕ) (t : ℝ) : raySpectrum p t =
    diagonal (fun i : Idx => if 3*i.1.val+i.2.val < p then
       (((1+t)/(9+(p:ℝ)*t):ℝ):ℂ) else ((1/(9+(p:ℝ)*t):ℝ):ℂ)) := by
  ext i j
  by_cases h : i=j
  · subst j
    by_cases e : 3*i.1.val+i.2.val < p <;>
      simp [raySpectrum,rayState,canonical,e,Complex.real_smul,div_eq_mul_inv]
    ring
  · simp [raySpectrum,rayState,canonical,h]

theorem ray_density {p : ℕ} {P : Op} (hp : IsProjection p P)
    {t : ℝ} (ht : 0 ≤ t) : Density (rayState p t P) := by
  obtain ⟨hh,hi,hr⟩ := hp
  have hn : 0 < 9+(p:ℝ)*t := by positivity
  constructor
  · exact (PosSemidef.one.add ((project_pos hh hi).smul ht)).smul (inv_pos.mpr hn).le
  · have h1 : (1:Op).trace = 9 := by
      rw [trace_one,Fintype.card_prod,Fintype.card_fin]
      norm_num
    rw [rayState,trace_smul,trace_add,trace_smul,h1,trace_rank hh hi,hr,
        Complex.real_smul,Complex.real_smul]
    have e : (9 + (t:ℂ) * p : ℂ) = ((9 + (p:ℝ) * t : ℝ) : ℂ) := by push_cast; ring
    rw [e, ← Complex.ofReal_mul, inv_mul_cancel₀ hn.ne', Complex.ofReal_one]

theorem conjugate_projection {p : ℕ} {P U : Op} (hp : IsProjection p P) (hu : Uᴴ*U=1) :
    IsProjection p (U*P*Uᴴ) := by
  obtain ⟨hh,hi,hr⟩ := hp
  have he : Uᴴ * (U * P * Uᴴ) * U = P := by
    rw [← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, hu, one_mul, Matrix.mul_assoc, hu, mul_one]
  refine ⟨?_, ?_, le_antisymm ?_ ?_⟩
  · show (U * P * Uᴴ)ᴴ = U * P * Uᴴ
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hh.eq,Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, hu, one_mul,
      ← Matrix.mul_assoc, Matrix.mul_assoc U, hi]
  · exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hr.le)
  · calc
      p = (Uᴴ * (U * P * Uᴴ) * U).rank := by rw [he, hr]
      _ ≤ (Uᴴ * (U * P * Uᴴ)).rank := rank_mul_le_left _ _
      _ ≤ _ := rank_mul_le_right _ _

theorem conjugate_ray {p : ℕ} {t : ℝ} {P U : Op} (hu : Uᴴ*U=1) :
    U * rayState p t P * Uᴴ = rayState p t (U * P * Uᴴ) := by
  have hv : U*Uᴴ=1 := mul_eq_one_comm.mp hu
  rw [rayState,rayState,Matrix.mul_smul,Matrix.smul_mul,mul_add,mul_one,add_mul,hv,
      Matrix.mul_smul,Matrix.smul_mul]

private theorem zero_one_eigen {P : Op} (hh : P.IsHermitian) (hi : P*P=P) (i : Idx) :
    hh.eigenvalues i=0 ∨ hh.eigenvalues i=1 := by
  let U : Op := hh.eigenvectorUnitary
  let c : Idx → ℂ := fun j => hh.eigenvalues j
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self hh.eigenvectorUnitary
  have he : P = U * diagonal c * Uᴴ := hh.spectral_theorem
  have e : Uᴴ * P * U = diagonal c := by
    rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,one_mul,Matrix.mul_assoc,hu,mul_one]
  have hpu : P * U = U * diagonal c := by rw [he,Matrix.mul_assoc,hu,mul_one]
  have hid : diagonal c * diagonal c = diagonal c := by
    calc
      _ = Uᴴ * P * (U * diagonal c) := by rw [← Matrix.mul_assoc,e]
      _ = diagonal c := by rw [← hpu,← Matrix.mul_assoc,Matrix.mul_assoc Uᴴ P P,hi,e]
  rw [Matrix.diagonal_mul_diagonal] at hid
  have H := congrFun (congrFun hid i) i
  simp only [Matrix.diagonal_apply_eq] at H
  by_cases hz : c i=0
  · left
    simpa [c] using hz
  · right
    have h : c i=1 := mul_left_cancel₀ hz (H.trans (mul_one _).symm)
    simpa [c] using h

private theorem binary_le {m : ℕ} {a b : Fin m → ℝ} (ha : Antitone a) (hb : Antitone b)
    (za : ∀ i, a i=0 ∨ a i=1) (zb : ∀ i, b i=0 ∨ b i=1)
    (hs : ∑ i, a i = ∑ i, b i) (i : Fin m) : a i ≤ b i := by
  by_contra! h
  have hgt : ∑ j, b j < ∑ j, a j := by
    apply Finset.sum_lt_sum _ ⟨i,Finset.mem_univ i,h⟩
    intro j _
    rcases le_total i j with hij|hji
    · have e := hb hij
      rcases za i with a0|a1 <;> rcases zb i with b0|b1 <;> rcases za j with u|v <;> linarith
    · have e := ha hji
      rcases za i with a0|a1 <;> rcases zb i with b0|b1 <;> rcases zb j with u|v <;> linarith
  exact (ne_of_lt hgt) hs.symm

private theorem eigen_same {P Q : Op} (hp : P.IsHermitian) (hq : Q.IsHermitian)
    (pi : P*P=P) (qi : Q*Q=Q) (hr : P.rank = Q.rank) : hp.eigenvalues = hq.eigenvalues := by
  let e : Fin (Fintype.card Idx) ≃ Idx := Fintype.equivOfCardEq (Fintype.card_fin _)
  have ha : Antitone (hp.eigenvalues ∘ e) := by
    intro i j hij
    change hp.eigenvalues₀ (e.symm (e j)) ≤ hp.eigenvalues₀ (e.symm (e i))
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact hp.eigenvalues₀_antitone hij
  have hb : Antitone (hq.eigenvalues ∘ e) := by
    intro i j hij
    change hq.eigenvalues₀ (e.symm (e j)) ≤ hq.eigenvalues₀ (e.symm (e i))
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact hq.eigenvalues₀_antitone hij
  have hs : (∑ i, (hp.eigenvalues ∘ e) i) = ∑ i, (hq.eigenvalues ∘ e) i := by
    simp only [Function.comp_apply,e.sum_comp]
    have H : P.trace = Q.trace := by rw [trace_rank hp pi,trace_rank hq qi,hr]
    rw [hp.trace_eq_sum_eigenvalues,hq.trace_eq_sum_eigenvalues] at H
    exact_mod_cast H
  have za := fun i => zero_one_eigen hp pi (e i)
  have zb := fun i => zero_one_eigen hq qi (e i)
  funext j
  obtain ⟨i,rfl⟩ := e.surjective j
  exact le_antisymm (binary_le ha hb za zb hs i) (binary_le hb ha zb za hs.symm i)

theorem same_orbit {p : ℕ} {P Q : Op} (hP : IsProjection p P) (hQ : IsProjection p Q) :
    ∃ U : Op, Uᴴ*U=1 ∧ U*P*Uᴴ=Q := by
  obtain ⟨hp,pi,pr⟩ := hP
  obtain ⟨hq,qi,qr⟩ := hQ
  let V : Op := hp.eigenvectorUnitary
  let W : Op := hq.eigenvectorUnitary
  have hv : Vᴴ*V=1 := Unitary.coe_star_mul_self hp.eigenvectorUnitary
  have hw : Wᴴ*W=1 := Unitary.coe_star_mul_self hq.eigenvectorUnitary
  have vh : V*Vᴴ=1 := mul_eq_one_comm.mp hv
  let D : Op := diagonal fun i => (hq.eigenvalues i : ℂ)
  have hp' : P = V * D * Vᴴ := by
    unfold D
    rw [← eigen_same hp hq pi qi (pr.trans qr.symm)]
    exact hp.spectral_theorem
  have hq' : Q = W * D * Wᴴ := hq.spectral_theorem
  refine ⟨W*Vᴴ,?_,?_⟩
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
        Matrix.mul_assoc V Wᴴ W,hw,mul_one,vh]
  · have h : W*Vᴴ*V=W := by rw [Matrix.mul_assoc,hv,mul_one]
    rw [hp',hq',conjTranspose_mul,conjTranspose_conjTranspose,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,h,
      Matrix.mul_assoc (W*D) Vᴴ V,hv,mul_one]

theorem absolute_iff_forall {p : ℕ} (h : p=4 ∨ p=5 ∨ p=6) {t : ℝ} (ht : 0 ≤ t)
    {C : Op → Prop} (hc : ∀ {A : Op} {a : ℝ}, 0 ≤ a → C A → C (a • A)) :
    Absolutely C (raySpectrum p t) ↔
    ∀ P : Op, P.IsHermitian → P*P=P → P.rank=p → C (1+t • P) := by
  constructor
  · intro H P hh hi hr
    obtain ⟨U,hu,he⟩ := same_orbit (canonical_projection h) (show IsProjection p P from ⟨hh,hi,hr⟩)
    have v := H U hu
    rw [raySpectrum,conjugate_ray hu,he,rayState] at v
    have ha : 0 < 9+(p:ℝ)*t := by positivity
    have u := hc ha.le v
    rwa [smul_smul,mul_inv_cancel₀ ha.ne',one_smul] at u
  · intro H U hu
    obtain ⟨hh,hi,hr⟩ := conjugate_projection (canonical_projection h) hu
    rw [raySpectrum,conjugate_ray hu,rayState]
    exact hc (by positivity) (H _ hh hi hr)

theorem abs_sep_iff {p : ℕ} (h : p=4 ∨ p=5 ∨ p=6) {t : ℝ} (ht : 0 ≤ t) :
    Absolutely Sep (raySpectrum p t) ↔ AllSep p t :=
  absolute_iff_forall h ht (fun ha hA => Sep.scale ha hA)
theorem abs_ppt_iff {p : ℕ} (h : p=4 ∨ p=5 ∨ p=6) {t : ℝ} (ht : 0 ≤ t) :
    Absolutely PPT (raySpectrum p t) ↔ AllPPT p t :=
  absolute_iff_forall h ht (fun ha hA => ppt_scale ha hA)

end
end Wave
#print axioms Wave.same_orbit
#print axioms Wave.ray_density
#print axioms Wave.spectrum_diagonal
#print axioms Wave.abs_sep_iff
#print axioms Wave.abs_ppt_iff
