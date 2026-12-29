import EndLifting

/-!
# A positive fixed terminal block contradicts the two stream cuts
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/

namespace Sum301.Ends
open OMA.S_oeis_a301743
open Crossings

theorem small_prefix {a : ℕ → ℕ} {N b r t p S T : ℕ}
    (base : b=10^(t+1)) (hr : 10^t ≤ r) (hl : r < b)
    (late : ∀ i ≥ N, b ∣ (b-1)*a i+r)
    (hs : b ∣ (b-1)*S+2*r) (hp : p=0 ∨ ∃ l, a l=p)
    (eq : S = p + 10^(D p).length*T) :
    p ≤ (Finset.range N).sup a := by
  rcases hp with rfl|⟨l,rfl⟩
  · omega
  by_cases he : l<N
  · exact Finset.le_sup (Finset.mem_range.mpr he)
  have h := late l (by omega)
  have hd : b^1 ∣ (b-1)*a l+r := by simpa using h
  have hf := width_divides base hr hl hd
  rw [pow_one] at hf
  replace hf : b ∣ 10^(D (a l)).length := by simpa only [D,List.length_reverse] using hf
  rw [eq,Nat.mul_add,Nat.add_right_comm] at hs
  have h' := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hf T) (b-1))).mpr hs
  rw [show 2*r=r+r by omega,←Nat.add_assoc] at h'
  have hdiv := (Nat.dvd_add_iff_right h).mpr h'
  have rp : 0 < r := (Nat.pow_pos (by decide : 0 < 10)).trans_le hr
  exact False.elim (hl.not_ge (Nat.le_of_dvd rp hdiv))

theorem long_prefix {b r t d p : ℕ} (base : b=10^(t+1))
    (res : r=10^t*d) (hp : 0<p) (eq : (b-1)*p+2*r = 10^(D p).length*r) :
    b ∣ 10^(D p).length := by
  have ht : 10^t ∣ b := by rw [base,pow_succ];exact dvd_mul_right _ _
  have hd : 10^t ∣ r := ⟨d,res⟩
  have h1 : 10^t ∣ (b-1)*p+2*r := eq.symm ▸ dvd_mul_of_dvd_right hd _
  have h2 := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hd 2)).mpr h1
  have h3 : (b-1)*p + p = b*p := by
    have hb : 0 < b := by rw [base];positivity
    rw [← Nat.succ_mul,show (b-1).succ=b by omega]
  have pd : 10^t ∣ p :=
    (Nat.dvd_add_iff_right h2).mpr (by rw [h3];exact dvd_mul_of_dvd_left ht p)
  have high := Nat.le_of_dvd hp pd
  have lt := (Nat.lt_digits_length_iff (by decide : 1 < 10) p).mpr high
  rw [base]
  simp only [D,List.length_reverse]
  exact Nat.pow_dvd_pow 10 lt

/-- There is one time after which a sum-stream cut transfers one
additional block of divisibility from the corresponding term cut. -/
theorem stable_cut {a : ℕ → ℕ} {s b r t d : ℕ} (cut : Guarded a s) (ha : Valid a)
    (base : b=10^(t+1)) (res : r=10^t*d)
    (hr : 10^t ≤ r) (hl : r < b)
    (lifts : ∀ k, ∃ N, ∀ i ≥ N, b^k ∣ (b-1)*a i+r) :
    ∃ N, ∀ i ≥ N, ∃ j ≥ i, ∃ f : ℕ, b ∣ f ∧
      (b-1)*V (digitStr (sums a) (i+1))+2*r = f*((b-1)*V (digitStr a (j+1))+r) := by
  have hb : 1<b := by rw [base];exact Nat.one_lt_pow (by omega) (by decide)
  obtain ⟨M,hM⟩ := lifts 1
  simp only [pow_one] at hM
  let H := (Finset.range M).sup a
  let k := (b-1)*H+2*r + 10^(D H).length*r + 1
  have big : k < b^k := Nat.lt_pow_self hb
  obtain ⟨K,hK⟩ := lifts k
  obtain ⟨A,hA⟩ := ahead ha
  refine ⟨s+K+A,?_⟩
  intro i hi
  obtain ⟨j,hj,p,hp,eq⟩ := cut_value cut ha (show s ≤ i by omega) (hA i (by omega))
  have hs := (sum_congruence base hr hl (hK (i+1) (by omega))).mpr (hK i (by omega))
  have ht := at_term base hr hl (hK j (by omega))
  have small : p ≤ H := small_prefix base hr hl hM
    ((dvd_pow_self b (by unfold k;omega : k≠0)).trans hs) hp eq
  have e1 : (b-1)*p+2*r < b^k := by
    have he := Nat.mul_le_mul_left (b-1) small
    apply lt_trans _ big
    unfold k;omega
  have e2 : 10^(D p).length*r < b^k := by
    have he := Nat.mul_le_mul_right r (Nat.pow_le_pow_right (by decide : 0<10) (len_mono small))
    apply lt_trans _ big
    unfold k;omega
  have ex := splice eq hs ht e1 e2
  have ep : (b-1)*p+2*r = 10^(D p).length*r := by
    rw [eq] at ex
    rw [Nat.mul_add, Nat.mul_add (10^(D p).length),
      Nat.mul_left_comm (b-1) (10^(D p).length)] at ex
    omega
  have pos : 0 < p := by
    by_contra! h
    rw [show p=0 by omega] at ep
    simp only [D,Nat.digits_zero,List.reverse_nil,List.length_nil,pow_zero,
      Nat.mul_zero,Nat.zero_add,Nat.one_mul] at ep
    have : 0 < 10^t := by positivity
    omega
  exact ⟨j,hj,_,long_prefix base res pos ep,ex⟩

/-- No nonzero last significant digit can persist at a fixed decimal
position. This includes every constant nonzero units digit. -/
theorem no_fixed_tail {a : ℕ → ℕ} {s : ℕ} (cut : Guarded a s) (ha : Valid a)
    (t d : ℕ) (hd : 0 < d) (hd' : d < 10) (M : ℕ) :
    ∃ i ≥ M, a i % 10^(t+1) ≠ 10^t*d := by
  by_contra! h
  let b := 10^(t+1)
  let r := 10^t*d
  have hb : 1 < b := Nat.one_lt_pow (by omega) (by decide)
  have hr : 10^t ≤ r := Nat.le_mul_of_pos_right _ hd
  have hl : r < b := by
    unfold r b
    rw [pow_succ]
    exact Nat.mul_lt_mul_of_pos_left hd' (by positivity)
  have lifts := lift_terminal cut ha (t:=t) (b:=b) (r:=r) rfl rfl hd hd' ⟨M,h⟩
  obtain ⟨N,hN⟩ := stable_cut cut ha rfl rfl hr hl lifts
  have uniform (k : ℕ) : ∀ i ≥ N, b^k ∣ (b-1)*a i+r := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨K,hK⟩ := lifts (k+1)
      suffices aux : ∀ m : ℕ, (∀ i ≥ m, b^(k+1) ∣ (b-1)*a i+r) →
          ∀ i ≥ N, b^(k+1) ∣ (b-1)*a i+r from aux K hK
      intro m
      induction m with
      | zero => exact fun h i _ => h i (by omega)
      | succ m prev =>
        intro h
        by_cases hm : m < N
        · exact fun i hi => h i (by omega)
        apply prev
        intro i hi
        have late : N ≤ i := by omega
        · obtain ⟨j,hj,f,hf,eq⟩ := hN i late
          apply (sum_congruence (t:=t) rfl hr hl (h (i+1) (by omega))).mp
          rw [eq,pow_succ']
          exact Nat.mul_dvd_mul hf (at_term (t:=t) rfl hr hl (ih j (by omega)))
  let X := (b-1)*a N+r
  have pos : 0 < X := by
    have : 0 < 10^t := by positivity
    unfold X;omega
  exact (Nat.lt_pow_self hb (n:=X)).not_ge (Nat.le_of_dvd pos (uniform X N le_rfl))

end Sum301.Ends
