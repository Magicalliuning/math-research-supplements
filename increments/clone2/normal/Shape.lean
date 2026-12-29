import normal.Factor

/-! Every degree at once, with a single extra right endpoint factor in odd degree. -/
noncomputable section
namespace Clone2.Normal
open Polynomial Set

inductive Shape (l r : ℝ) : ℕ → (ℝ → ℝ) → Prop
  | unit : Shape l r 0 (fun _ => 1)
  | right : Shape l r 1 (fun t => 1-t/r)
  | pair {n f} (c : ℝ) (hc : c ∈ Icc l r) (h : Shape l r n f) :
      Shape l r (n+2) (fun t => (1-t/c)^2 * f t)

variable {l r : ℝ} {n : ℕ} {f : ℝ → ℝ}

theorem Shape.step (hr : l < r) (h : Shape l r n f) :
    Shape l r (n+1) (fun t => (1-t/r)*f t) := by
  induction h with
  | unit => simpa using (Shape.right (l:=l) (r:=r))
  | right =>
    have h := Shape.pair r ⟨hr.le,le_rfl⟩ (Shape.unit (l:=l) (r:=r))
    simpa [sq] using h
  | @pair n f c hc _ ih =>
    have he : (fun t => (1-t/r)*((1-t/c)^2 * f t)) =
        (fun t => (1-t/c)^2*((1-t/r)*f t)) := by ext;ring
    rw [he]
    exact Shape.pair c hc ih

theorem Shape.nonneg (hl : 0 < l) (h : Shape l r n f)
    (t : ℝ) (ht : t ∈ Icc l r) : 0 ≤ f t := by
  induction h with
  | unit => exact zero_le_one
  | right => exact sub_nonneg.mpr ((div_le_one (hl.trans_le (ht.1.trans ht.2))).mpr ht.2)
  | pair _ _ _ ih => exact mul_nonneg (sq_nonneg _) ih

theorem touch (hl : 0 < l) (hr : l < r) {p : ℝ[X]} (hp : On p l r)
    (h0 : p.eval 0 = 1) (hn : p.natDegree ≤ n+1) :
    ∃ c ∈ Icc l r, ∃ q : ℝ[X], q.eval 0 = 1 ∧ q.natDegree ≤ n+1 ∧
      On q l r ∧ q.eval c = 0 ∧ ∀ t ∈ Icc l r, q.eval t ≤ p.eval t := by
  have hc : ContinuousOn (fun t => p.eval t/t) (Icc l r) :=
    p.continuousOn.div continuousOn_id (fun _ ht => (hl.trans_le ht.1).ne')
  obtain ⟨c,hc',hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hr.le) hc
  let a := p.eval c/c
  have hcp := hl.trans_le hc'.1
  have ha : 0 ≤ a := div_nonneg (hp c hc') hcp.le
  refine ⟨c,hc',p-C a*X,by simp [h0],?_,?_,?_,?_⟩
  · apply (natDegree_sub_le _ _).trans
    exact max_le hn ((natDegree_C_mul_le _ _).trans (by simp))
  · intro t ht
    simp only [eval_sub,eval_mul,eval_C,eval_X]
    exact sub_nonneg.mpr ((le_div_iff₀ (hl.trans_le ht.1)).mp (hm ht))
  · simp [a,div_mul_cancel₀ _ hcp.ne']
  · intro t ht
    simp only [eval_sub,eval_mul,eval_C,eval_X]
    exact sub_le_self _ (mul_nonneg ha (hl.le.trans ht.1))

theorem normalized (hl : 0 < l) (hr : l < r) (n : ℕ)
    {p : ℝ[X]} (hp : On p l r) (h0 : p.eval 0 = 1) (hn : p.natDegree ≤ n) :
    ∃ f, Shape l r n f ∧ ∀ t ∈ Icc l r, f t ≤ p.eval t := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    cases n with
    | zero =>
      refine ⟨_,Shape.unit,?_⟩
      intro t _
      have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hn)
      rw [he,eval_C] at h0 ⊢
      exact h0.ge
    | succ n =>
      obtain ⟨c,hc,q,hq,hd,hq',hz,hle⟩ := touch hl hr hp h0 hn
      rcases hc.2.eq_or_lt with h|h
      · subst c
        obtain ⟨u,hu,hd',he⟩ := extract (hl.trans hr) (by rw [hq];norm_num : q.eval 0 ≠ 0) hz
        have hneg : On (-u) l r := by
          apply extend hr (-u).continuous
          intro t ht
          have h' := hq' t ⟨ht.1.le,ht.2.le⟩
          rw [he] at h'
          rw [eval_neg]
          apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr ((div_lt_one (hl.trans hr)).mpr ht.2))
          linarith only [h']
        obtain ⟨f,hf,hf'⟩ := ih n (by omega) hneg (by simp [hu,hq])
          (by rw [natDegree_neg]; omega)
        refine ⟨_,hf.step hr,?_⟩
        intro t ht
        apply le_trans _ (hle t ht)
        have hm := mul_le_mul_of_nonneg_left (hf' t ht)
          (sub_nonneg.mpr ((div_le_one (hl.trans hr)).mpr ht.2))
        rw [eval_neg] at hm
        rw [he]
        linarith only [hm]
      · obtain ⟨u,hu,hd',hu',he⟩ := pair hl hc.1 h hq' hq hz
        obtain ⟨f,hf,hf'⟩ := ih (n-1) (by omega) hu' hu (by omega)
        have hn' : n+1=n-1+2 := by omega
        refine ⟨_,hn'.symm ▸ Shape.pair c hc hf,?_⟩
        intro t ht
        exact (mul_le_mul_of_nonneg_left (hf' t ht) (sq_nonneg _)).trans
          ((he t ht).trans (hle t ht))

theorem majorant (hl : 0 < l) (hr : l < r) {p : ℝ[X]}
    (hn : p.natDegree ≤ n) (hp : ∀ t ∈ Icc l r, 1/t ≤ p.eval t) :
    ∃ f, Shape l r n f ∧ ∀ t ∈ Icc l r,
      1/t ≤ (1+(t/l-1)*f t)/t ∧ (1+(t/l-1)*f t)/t ≤ p.eval t := by
  let q := X*p-1
  have hq : On q l r := by
    intro t ht
    simp only [q,eval_sub,eval_mul,eval_X,eval_one]
    rw [mul_comm]
    exact sub_nonneg.mpr ((div_le_iff₀ (hl.trans_le ht.1)).mp (hp t ht))
  have hd : q.natDegree ≤ n+1 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply natDegree_mul_le.trans
      rw [natDegree_X];omega
    · simp
  obtain ⟨u,hu,hd',hu',he⟩ := first hl hr hq (by simp [q])
  obtain ⟨f,hf,hf'⟩ := normalized hl hr n hu' hu (by omega)
  refine ⟨f,hf,?_⟩
  intro t ht
  have ht' := hl.trans_le ht.1
  have ha := sub_nonneg.mpr ((one_le_div hl).mpr ht.1)
  constructor
  · exact div_le_div_of_nonneg_right (le_add_of_nonneg_right
      (mul_nonneg ha (hf.nonneg hl t ht))) ht'.le
  · have hd'' := (mul_le_mul_of_nonneg_left (hf' t ht) ha).trans (he t ht)
    simp only [q,eval_sub,eval_mul,eval_X,eval_one] at hd''
    exact (div_le_iff₀ ht').mpr (by linarith only [hd''])

end Clone2.Normal
