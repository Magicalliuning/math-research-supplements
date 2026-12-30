import Deform
open Filter Set Topology
noncomputable section
namespace V13.Orbit
variable {ι : Type} [Fintype ι] {v : ι → E} {p : ι → ι} {r : ι}

theorem permitted (h : Shape v) (w : works v r p) (u : E) {a b : ℝ}
    (less : a*(inner ℝ u (spoke v r))^2 < b*‖spoke v r‖^2)
    (safe : ∀ i ∈ tight v r p, a*loss v p u i ≤ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), deform u a b t ∈ allowed v r p := by
  have norm : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, ‖deform u a b t (spoke v i)‖ ≤ ‖spoke v r‖ := by
    rw [eventually_all]
    intro i
    by_cases n : i = r
    · subst i;exact rootSoon _ _ less
    have s := strictRoot h w n
    have lt := soon (f:=fun t => (1-t*b)^2 * (‖spoke v i‖^2 +
        t*a*(2+t*a*‖u‖^2)*(inner ℝ u (spoke v i))^2))
      (g:=fun _ => ‖spoke v r‖^2) (by fun_prop) continuous_const
      (by simp;exact pow_lt_pow_left₀ s (norm_nonneg _) (by decide))
    filter_upwards [lt] with t ht
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [normDeform];exact ht.le
  have steps : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, i ≠ r → 0 ≤ score v p (deform u a b t) i := by
    rw [eventually_all]
    intro i
    by_cases n : i = r
    · exact Eventually.of_forall fun _ ne => False.elim (ne n)
    have non : 0 ≤ slack v p i := (arrow_iff h _ _).mp (w i n).2
    rcases non.eq_or_lt with eq|strict
    · have ok := safe i ⟨n,eq.symm⟩
      have q := soon (f:=fun _ => (0:ℝ)) (g:=fun t => 2+t*a*‖u‖^2)
        continuous_const (by fun_prop) (by norm_num)
      filter_upwards [self_mem_nhdsWithin,q] with t ht ht' _
      change 0 < t at ht
      rw [scoreDeform]
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr
        ((mul_nonpos_of_nonneg_of_nonpos (mul_pos ht ht').le ok).trans non))
    · have q := soon (f:=fun t => t*(2+t*a*‖u‖^2)*(a*loss v p u i))
        (g:=fun _ => slack v p i) (by fun_prop) continuous_const (by simpa using strict)
      filter_upwards [q] with t lt _
      rw [scoreDeform]
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr lt.le)
  exact (norm.and steps).mono fun _ g => g

def contrast (x u : E) := ‖u‖^2*‖x‖^2 - 3*(inner ℝ u x)^2

/-- The sign of the rank-one objective derivative must be detected by
some tight pair, with the corresponding sign of its projected product. -/
theorem catches (h : Shape v) (w : works v r p) (m : maximal v r p)
    (u : E) (a : ℝ) (sgn : 0 < a*contrast (spoke v r) u) :
    ∃ i ∈ tight v r p, 0 < a*loss v p u i := by
  have R : 0 < ‖spoke v r‖^2 :=
    sq_pos_of_pos (norm_sub_pos_iff.mpr (rootNe h.body (mono_of_works h w)))
  have lo : a*(inner ℝ u (spoke v r))^2 / ‖spoke v r‖^2 < a*‖u‖^2/3 := by
    rw [div_lt_iff₀ R]
    unfold contrast at sgn;linarith
  obtain ⟨b,hb,bt⟩ := exists_between lo
  by_contra! none
  have feasible := permitted h w u ((div_lt_iff₀ R).mp hb) none
  have bigger := detSoon u (a:=a) (b:=b) (by linarith)
  obtain ⟨t,ok,bad⟩ := (feasible.and bigger).exists
  exact bad.not_ge ((le_abs_self _).trans (m _ ok))

def signedTest (v : ι → E) (r : ι) (p : ι → ι) :=
  ∀ u : E, contrast (spoke v r) u ≠ 0 →
    ∃ i ∈ tight v r p, 0 < contrast (spoke v r) u * loss v p u i

theorem signLaw (h : Shape v) (w : works v r p) (m : maximal v r p) :
    signedTest v r p := fun u ne =>
  catches h w m u _ (mul_self_pos.mpr ne)

theorem signFixed (r : ι) (p : ι → ι) :
    (∃ v : ι → E, Shape v ∧ works v r p) ↔
    ∃ v : ι → E, Shape v ∧ works v r p ∧ signedTest v r p := by
  constructor
  · rintro ⟨v,h,w⟩
    obtain ⟨L,s,t,m⟩ := optimize h w
    exact ⟨_,s,t,signLaw s t m⟩
  · exact fun ⟨v,h,w,_⟩ => ⟨v,h,w⟩

end V13.Orbit
