import Track

/-!
# Decoding earlier odd entries in A266191
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
Source https://oeis.org/A266191 . Apache 2.0.
-/

namespace Odd266.Decode
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R1_H1_R1
open OMA.R_oeis_a266191_R1_H1_R1_H1_R1 Odd266.Barrier Odd266.Local
open Classical

lemma separated_lt {t s u v : ℕ} (hu : 0 < u) (h : u < 2^t) (ht : t < s) :
    (2^t+1)*u ≠ (2^s+1)*v := by
  intro he
  have hl : 2^t+1 < 2^s+1 :=
    Nat.succ_lt_succ (Nat.pow_lt_pow_right (by decide) ht)
  have hv : v < u := by
    by_contra! hle
    have hh := (Nat.mul_lt_mul_of_pos_right hl hu).trans_le (Nat.mul_le_mul_left _ hle)
    exact hh.ne he
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le ht.le
  rw [hr,pow_add,add_mul,one_mul,add_mul,one_mul,mul_assoc] at he
  have hm := congrArg (fun z : ℕ => z%2^t) he
  rw [Nat.mul_add_mod_self_left,Nat.mul_add_mod_self_left,
    Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (hv.trans h)] at hm
  omega

/-- The exponent does not have to be recorded separately. -/
theorem decode {t s u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (h : u < 2^t) (g : v < 2^s) (he : (2^t+1)*u = (2^s+1)*v) :
    t = s ∧ u = v := by
  rcases lt_trichotomy t s with hl|hl|hl
  · exact (separated_lt hu h hl he).elim
  · subst s
    exact ⟨rfl,Nat.mul_left_cancel (by positivity) he⟩
  · exact (separated_lt hv g hl he.symm).elim

def early (m : ℕ) := 4*c (m+4)*prod m < 2^e (m+4)
noncomputable def w (m : ℕ) := (2^(e (m+4)-1)+1)*c (m+4)

lemma parse {m : ℕ} (h : early m) :
    1 ≤ e (m+4) ∧ c (m+4) < 2^(e (m+4)-1) := by
  have hu := (odd (i:=m+4) (by omega)).pos
  have hp := ppos m
  have he := (Nat.le_mul_of_pos_right (4*c (m+4)) hp).trans_lt h
  have hh : 1 ≤ e (m+4) := by
    by_contra! hl
    rw [show e (m+4)=0 by omega,pow_zero] at he
    omega
  have he' := he
  conv_rhs at he' => rw [← Nat.sub_add_cancel hh,pow_succ]
  exact ⟨hh,by omega⟩

lemma encoded {m : ℕ} (h : early m) :
    w m ∈ inventory m ∧ a (m+4) < 2*w m := by
  obtain ⟨z,hz,hl,he⟩ := prior_exact h
  change z = w m at he
  rw [← he]
  exact ⟨(Finset.mem_filter.mp hz).1,hl⟩

lemma unique {m n : ℕ} (hm : early m) (hn : early n) (he : w m=w n) : m=n := by
  obtain ⟨h1,h2⟩ := parse hm
  obtain ⟨h3,h4⟩ := parse hn
  obtain ⟨hs,hu⟩ := decode (odd (by omega)).pos (odd (by omega)).pos h2 h4 he
  have ha : a (m+4)=a (n+4) := by
    rw [← rep (m+4),←rep (n+4),hu,show e (m+4)=e (n+4) by omega]
  have : m+2=n+2 := injective_shift ha
  omega

/-- No time factor and no length weight in the cost of these visits.
The cutoff is on the actual new term, with an arbitrary finite set
of observation times. -/
theorem exact_tail (A : Finset ℕ) (N L : ℕ) (ha : ∀ m ∈ A, m ≤ N) :
    (A.filter (fun m => early m ∧ 2*L ≤ a (m+4))).card ≤
      ((inventory N).filter (fun x => L < x)).card := by
  apply Finset.card_le_card_of_injOn w
  · intro m hm
    obtain ⟨hm,he,hl⟩ := Finset.mem_filter.mp hm
    obtain ⟨hi,hb⟩ := encoded he
    exact Finset.mem_filter.mpr ⟨stock_mono (ha _ hm) hi,by omega⟩
  · exact fun _ hi _ hj h => unique (Finset.mem_filter.mp hi).2.1
      (Finset.mem_filter.mp hj).2.1 h

/-- An early visit forces not only the last shifted copy. Every
intermediate exponent with enough separating space has already
supplied an odd term on that shifted ray. -/
theorem shifted {m t : ℕ} (ht : 2 ≤ t) (hlo : 2 * (c (m+4) * prod m) < 2^t)
    (hhi : t < e (m+4)) :
    (2^t+1)*c (m+4) ∈ inventory m := by
  have h := odd (i:=m+4) (by omega)
  have ho : Odd ((2^t+1)*c (m+4)) :=
    ((even_two.pow_of_ne_zero (by omega : t ≠ 0)).add_odd (by decide : Odd 1)).mul h
  refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (cheaper ho.pos ?_ ?_),ho⟩
  · rw [← rep (m+4)]
    apply Nat.mul_lt_mul_of_pos_right _ h.pos
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hhi
    have hs : 1 < 2^t := Nat.one_lt_pow (by omega) (by decide)
    change 2^(t+1) ≤ 2^e (m+4) at hh
    rw [pow_succ] at hh
    omega
  · rw [show (2^t+1)*c (m+4)*prod m = c (m+4)*prod m + 2^t*(c (m+4)*prod m) by ring]
    exact fib_join (win_test m) (win_test m) hlo

end Odd266.Decode

namespace Odd266.Decode
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R1_H1_R1
open OMA.R_oeis_a266191_R1_H1_R1_H1_R1 Odd266.Barrier Odd266.Local
open Classical

lemma high_or_big {m t : ℕ} (he : 3*t+2 ≤ e (m+4))
    (h₀ : c (m+2) < 2^t) (h₁ : c (m+3) < 2^t) (h₂ : c (m+4) < 2^t) :
    early m ∧ 2*2^(3*t+1) ≤ a (m+4) := by
  have hp : prod m = c (m+2)*c (m+3) := core_mul (positive m) (positive (m+1))
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) he
  constructor
  · unfold early
    rw [mul_assoc,hp]
    apply lt_of_lt_of_le _ hh
    rw [show 3*t+2=2+(t+(t+t)) by omega,pow_add 2 2,pow_add 2 t,pow_add 2 t]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h₂
      (Nat.mul_lt_mul_of_lt_of_lt h₀ h₁)) (by decide)
  · rw [← pow_succ']
    exact hh.trans ((Nat.le_mul_of_pos_right _ (odd (i:=m+4) (by omega)).pos).trans_eq (rep _))

/-- A high valuation comes from one of three neighboring large
cores or spends a distinct earlier odd of a much larger scale. -/
theorem valuation_tail (N t : ℕ) :
    ((Finset.range N).filter (fun m => 3*t+2 ≤ e (m+4))).card ≤
      3 * ((Finset.range (N+2)).filter (fun m => 2^t ≤ c (m+2))).card +
      ((inventory N).filter (fun x => 2^(3*t+1) < x)).card := by
  let S := (Finset.range (N+2)).filter (fun m => 2^t ≤ c (m+2))
  let A := (Finset.range N).filter (fun m => 3*t+2 ≤ e (m+4))
  let B := A.filter (fun m => m ∉ S)
  let C := B.filter (fun m => m+1 ∉ S)
  let D := C.filter (fun m => m+2 ∉ S)
  have ha : A.card ≤ B.card + S.card := Odd266.Local.retain
    (g:=fun i => i) (fun _ _ h => h)
  have hb : B.card ≤ C.card + S.card := Odd266.Local.retain
    (g:=fun i => i+1) (fun _ _ h => Nat.add_right_cancel h)
  have hc : C.card ≤ D.card + S.card := Odd266.Local.retain
    (g:=fun i => i+2) (fun _ _ h => Nat.add_right_cancel h)
  have hn (m : ℕ) (hm : m<N+2) (h : m ∉ S) : c (m+2) < 2^t :=
    lt_of_not_ge fun hh => h (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm,hh⟩)
  have hd : D ⊆ (Finset.range N).filter (fun m => early m ∧ 2*2^(3*t+1) ≤ a (m+4)) := by
    intro m hm
    obtain ⟨hm,h₂⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm,h₁⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm,h₀⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hm
    have hr := Finset.mem_range.mp hm
    exact Finset.mem_filter.mpr ⟨hm,high_or_big he (hn _ (by omega) h₀)
      (hn _ (by omega) h₁) (hn _ (by omega) h₂)⟩
  have hh := (Finset.card_le_card hd).trans
    (exact_tail (Finset.range N) N (2^(3*t+1)) (fun _ h => (Finset.mem_range.mp h).le))
  change A.card ≤ 3*S.card + _
  omega

end Odd266.Decode

namespace Odd266.Decode
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R1_H1_R1
open OMA.R_oeis_a266191_R1_H1_R1_H1_R1 Odd266.Barrier Odd266.Local
open Classical

/-- Every exceptionally high visit has its own earlier odd entry and
its exponent is at most the binary length of that entry. -/
lemma early_weight {m : ℕ} (h : early m) : e (m+4) ≤ bits (w m) := by
  have hs : 2^e (m+4) ≤ a (m+4) := (Nat.le_mul_of_pos_right _ (odd (by omega)).pos).trans_eq (rep _)
  have hl := (encoded h).2
  have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (w m)
  change w m < 2^bits (w m) at hh
  have hlt : 2^e (m+4) < 2^(bits (w m)+1) := by rw [pow_succ];omega
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt)

theorem weight (N : ℕ) :
    ∑ m ∈ (Finset.range N).filter early, e (m+4) ≤ ∑ x ∈ inventory N, bits x := by
  let A := (Finset.range N).filter early
  have hsub : A.image w ⊆ inventory N := by
    intro x hx
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hm
    exact stock_mono (Finset.mem_range.mp hi).le (encoded he).1
  have hinj : Set.InjOn w (A : Set ℕ) := fun _ hi _ hj h =>
    unique (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 h
  calc
    _ ≤ ∑ m ∈ A, bits (w m) := Finset.sum_le_sum (fun _ h => early_weight (Finset.mem_filter.mp h).2)
    _ = ∑ z ∈ A.image w, bits z := (Finset.sum_image hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

lemma middle {m : ℕ} (h : ¬ early m) :
    e (m+4) ≤ u (m+2)+u (m+3)+u (m+4)+1 := by
  have h₀ : 2^e (m+4) ≤ 4*c (m+4)*prod m := le_of_not_gt h
  have hp : prod m = c (m+2)*c (m+3) := core_mul (positive m) (positive (m+1))
  have h₁ : c (m+2) < 2^u (m+2) := Nat.lt_pow_succ_log_self (by decide) _
  have h₂ : c (m+3) < 2^u (m+3) := Nat.lt_pow_succ_log_self (by decide) _
  have h₃ : c (m+4) < 2^u (m+4) := Nat.lt_pow_succ_log_self (by decide) _
  have hh := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h₃
    (Nat.mul_lt_mul_of_lt_of_lt h₁ h₂)) (by decide : 0 < 4)
  rw [mul_assoc,hp] at h₀
  rw [show (4:ℕ) = 2^2 by decide,←pow_add,←pow_add,←pow_add] at hh
  rw [show (2:ℕ)^2=4 by decide] at hh
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (h₀.trans_lt hh)
  omega

lemma shift_total (N j : ℕ) (hj : j ≤ 2) :
    (∑ m ∈ Finset.range N, u (m+j+2)) ≤ ∑ i ∈ Finset.range (N+2), u (i+2) := by
  let f := fun m : ℕ => m+j
  have hi : Function.Injective f := fun a b h => Nat.add_right_cancel h
  have hs : (Finset.range N).image f ⊆ Finset.range (N+2) := by
    intro i h
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp h
    have := Finset.mem_range.mp hm
    exact Finset.mem_range.mpr (by unfold f;omega)
  have hh := Finset.sum_le_sum_of_subset (f:=fun i => u (i+2)) hs
  rwa [Finset.sum_image hi.injOn] at hh

theorem valuation_total (N : ℕ) :
    (∑ m ∈ Finset.range N, e (m+4)) ≤
      (∑ x ∈ inventory N, bits x) + 3 * (∑ i ∈ Finset.range (N+2), u (i+2)) + N := by
  let A := (Finset.range N).filter (fun m => ¬ early m)
  let g := fun m => u (m+2)+u (m+3)+u (m+4)+1
  have hh : (∑ m ∈ A, e (m+4)) ≤ ∑ m ∈ Finset.range N, g m :=
    (Finset.sum_le_sum (s:=A) (g:=g) (fun m hm => middle (Finset.mem_filter.mp hm).2)).trans
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  unfold g at hh
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib] at hh
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one] at hh
  have h₀ : (∑ m ∈ Finset.range N, u (m+2)) ≤ ∑ i ∈ Finset.range (N+2), u (i+2) :=
    shift_total N 0 (by decide)
  have h₁ : (∑ m ∈ Finset.range N, u (m+3)) ≤ ∑ i ∈ Finset.range (N+2), u (i+2) :=
    shift_total N 1 (by decide)
  have h₂ : (∑ m ∈ Finset.range N, u (m+4)) ≤ ∑ i ∈ Finset.range (N+2), u (i+2) :=
    shift_total N 2 (by decide)
  have he := weight N
  rw [← Finset.sum_filter_add_sum_filter_not (p:=early)]
  refine (Nat.add_le_add he (le_refl _)).trans ?_
  unfold A at hh
  omega

end Odd266.Decode

#print axioms Odd266.Decode.separated_lt
#print axioms Odd266.Decode.decode
#print axioms Odd266.Decode.parse
#print axioms Odd266.Decode.encoded
#print axioms Odd266.Decode.unique
#print axioms Odd266.Decode.exact_tail
#print axioms Odd266.Decode.shifted
#print axioms Odd266.Decode.high_or_big
#print axioms Odd266.Decode.valuation_tail
#print axioms Odd266.Decode.early_weight
#print axioms Odd266.Decode.weight
#print axioms Odd266.Decode.middle
#print axioms Odd266.Decode.shift_total
#print axioms Odd266.Decode.valuation_total
