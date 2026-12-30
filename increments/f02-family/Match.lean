import Cut

namespace F02
variable {c : ℕ} {x : ℕ → ℕ} {X n p k i : ℕ}

/-- The multipliers counted on the left of the matching. -/
def Forced (c X p k : ℕ) : Prop :=
  1 < k ∧ k ≤ X ∧ (p*k - c).Prime ∧ X * X ≤ p * (p * k) ∧
    ∀ r : ℕ, r.Prime → r ∣ k → r * X < p * k

/-- A forced multiple can only be entered through p and must be left without p. -/
lemma Cut.exit (h : Cut x X n p) (w : Walk c x) (big : x 0 < p)
    (fk : Forced c X p k) :
    ∃ i, i+1 < n ∧ x (i+1) = p*k ∧ p ∣ x i ∧ ¬ p ∣ x (i+2) := by
  obtain ⟨hk,hX,pr,_,small⟩ := fk
  obtain ⟨i,hi,e⟩ := h.used w big (by omega : 0 < k) hX pr
  obtain ⟨d,hd,dd⟩ := Nat.exists_prime_and_dvd hk.ne'
  have dx : d ∣ x (i+1) := by rw [e]; exact dd.trans (dvd_mul_left _ _)
  have lt : i+1 < n := by
    refine hi.lt_of_ne ?_
    rintro rfl
    exact (small d hd dd).not_ge ((Nat.mul_le_mul_left p hX).trans
      (Nat.mul_le_mul_right _ (h.least d hd dx)))
  obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd (w.edge i).ne'
  have dq1 := dq.trans (Nat.gcd_dvd_right _ _)
  have dq2 := dq.trans (Nat.gcd_dvd_left _ _)
  rw [e] at dq2
  have pin : p ∣ x i := by
    rcases hq.dvd_mul.mp dq2 with div | div
    · exact (Nat.prime_dvd_prime_iff_eq hq h.pp).mp div ▸ dq1
    · exact ((small q hq div).not_ge (e ▸ h.before i (by omega) q hq dq1)).elim
  refine ⟨i,lt,e,pin,fun next => ?_⟩
  have inc := w.earlier h.pp pin next (by omega) big
  rw [e] at inc
  exact (small d hd dd).not_ge (inc.le.trans (h.before _ lt d hd dx))

/-- Match an exit to the first later p-block of length at least two, also
allowing a terminal singleton. The no-intermediate-pair clause gives disjointness. -/
lemma Cut.match_one (h : Cut x X n p) (w : Walk c x) (big : x 0 < p)
    (fk : Forced c X p k) :
    ∃ i j q, i+1 < j ∧ j ≤ n ∧ p ∣ x i ∧ x (i+1) = p*k ∧ x j = p*q ∧ q ∣ x (j-1) ∧
      q.Prime ∧ q ≠ p ∧ k < q ∧ q ≤ X ∧ (p*q - c).Prime ∧
      ∀ t, i < t → t < j → p ∣ x t → ¬ p ∣ x (t+1) := by
  classical
  obtain ⟨i,hi,e,pin,pout⟩ := h.exit w big fk
  let mark := fun j => i+1 < j ∧ j ≤ n ∧ p ∣ x j ∧ (j = n ∨ p ∣ x (j+1))
  have ex : ∃ j, mark j := ⟨n,hi,le_rfl,h.atN,Or.inl rfl⟩
  let j := Nat.find ex
  obtain ⟨ij,jn,pj,last⟩ : mark j := Nat.find_spec ex
  have free (t : ℕ) (it : i+1 < t) (tj : t < j) (pt : p ∣ x t) (pt' : p ∣ x (t+1)) :
      False := Nat.find_min ex tj ⟨it,by omega,pt,Or.inr pt'⟩
  have far : i+2 < j := by
    by_contra! le
    exact pout (by rwa [show i+2 = j by omega])
  have gap : ¬ p ∣ x (j-1) :=
    fun u => free (j-1) (by omega) (by omega) u (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)])
  have high (t : ℕ) (it : i+1 < t) (pt : p ∣ x t) : p*k < x t :=
    e ▸ w.earlier h.pp pin pt it big
  have after (d : ℕ) (hd : d.Prime) (dv : d ∣ x j) (pd : p*d ≤ X) : p*k < d*X := by
    rcases eq_or_lt_of_le jn with eqn | lt
    · rw [eqn] at dv
      have dp := h.least d hd dv
      have px := (Nat.mul_le_mul_left _ dp).trans pd
      have cp := fk.2.2.2.1
      rw [← mul_assoc] at cp
      have kX := fk.2.1
      have xp : X ≤ p*p := Nat.le_of_mul_le_mul_right
        (cp.trans (Nat.mul_le_mul_left _ kX)) (by have := fk.1; omega : 0 < X)
      have xk : X ≤ k := Nat.le_of_mul_le_mul_left
        (cp.trans (Nat.mul_le_mul_right _ px)) (by have := fk.1; omega : 0 < X)
      have pk : p ∣ k := by rw [show k = p*p by omega]; exact dvd_mul_right _ _
      exact ((fk.2.2.2.2 p h.pp pk).not_ge (Nat.mul_le_mul_left _ kX)).elim
    · have pp := last.resolve_left lt.ne
      exact (high _ (by omega) pp).trans_le (h.before j lt d hd dv)
  have adj : 1 < Nat.gcd (x j) (x (j-1)) := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ j)] using w.edge (j-1)
  have before (q : ℕ) (hq : q.Prime) (dq : q ∣ x (j-1)) : x j ≤ q*X := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ j)] using h.before (j-1) (by omega) q hq dq
  obtain ⟨q,hq,ne,qu,kq,qX,eq⟩ :=
    return_prime h.pp (h.cap (j-1) (by omega)) fk.2.2.2.1 gap pj (high _ ij pj) adj before after
  refine ⟨i,j,q,ij,jn,pin,e,eq,qu,hq,ne,kq,qX,eq ▸ w.prime j,?_⟩
  intro t it tj pt pt'
  rcases eq_or_lt_of_le (show i+1 ≤ t by omega) with eq | lt
  · subst t; exact pout pt'
  · exact free t lt tj pt pt'

/-- Every forced exit needs its own larger prime multiplier. The return
was reached via the new prime, not via p. -/
theorem Cut.matching (h : Cut x X n p) (w : Walk c x) (big : x 0 < p) :
    ∃ f : {k // Forced c X p k} → ℕ, Function.Injective f ∧ ∀ a,
      (f a).Prime ∧ f a ≠ p ∧ a.val < f a ∧ f a ≤ X ∧ (p * f a - c).Prime ∧
      ∃ t, f a ∣ x t ∧ x (t+1) = p * f a := by
  classical
  choose i j f data using fun a : {k // Forced c X p k} => h.match_one w big a.property
  have sep (a b : {k // Forced c X p k}) (ab : i a < i b) : j a ≠ j b := by
    intro eq
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,free⟩ := data a
    obtain ⟨bj,_,pin,e,_⟩ := data b
    exact free (i b) ab (by omega) pin (e.symm ▸ dvd_mul_right p b.val)
  refine ⟨f, ?_, ?_⟩
  · intro a b eq
    obtain ⟨_,_,_,ea,ra,_⟩ := data a
    obtain ⟨_,_,_,eb,rb,_⟩ := data b
    rw [eq] at ra
    have jj := w.inj (ra.trans rb.symm)
    rcases lt_trichotomy (i a) (i b) with lt | e | gt
    · exact (sep a b lt jj).elim
    · rw [e] at ea
      exact Subtype.ext (Nat.eq_of_mul_eq_mul_left h.pp.pos (ea.symm.trans eb))
    · exact (sep b a gt jj.symm).elim
  · intro a
    obtain ⟨ij,_,_,_,eq,qu,hq,ne,lt,le,pr,_⟩ := data a
    exact ⟨hq,ne,lt,le,pr,j a-1,qu,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ j a)]⟩

end F02
#print axioms F02.Cut.matching
