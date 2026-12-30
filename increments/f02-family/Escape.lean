import Match

namespace F02
variable {c : ℕ} {x : ℕ → ℕ} {X n p : ℕ}

def Recurs (x : ℕ → ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ ∀ N, ∃ i ≥ N, p ∣ x i

/-- No successful multiplier through Y contains a prime ≤ B. -/
def Clear (c B p Y : ℕ) : Prop :=
  ∀ r : ℕ, r ≤ Y → (p*r - c).Prime → ∀ d : ℕ, d.Prime → d ∣ r → B < d

/-- Entirely arithmetic obstruction at a cutoff. No trajectory occurs in this predicate. -/
def Obstruction (c B X p : ℕ) : Prop :=
  p.Prime ∧ p ≤ X ∧ Clear c B p X ∧
  ∃ f : {k // Forced c X p k} → ℕ, Function.Injective f ∧ ∀ k,
    (f k).Prime ∧ f k ≠ p ∧ k.val < f k ∧ f k ≤ X ∧ (p * f k - c).Prime ∧
    Clear c B (f k) p

/-- For some fixed B and lower limit P, arbitrarily large cuts have no obstruction. -/
def Criterion (c : ℕ) : Prop :=
  ∃ B P : ℕ, ∀ M : ℕ, ∃ X ≥ M, ∀ p > P, ¬ Obstruction c B X p

lemma bound_small (no : ¬ Recurs x) (B : ℕ) :
    ∃ L, x 0 ≤ L ∧ ∀ i d, Nat.Prime d → d ≤ B → d ∣ x i → x i ≤ L ∧ x (i+1) ≤ L := by
  induction B with
  | zero =>
    refine ⟨x 0, le_rfl, fun i d hd le _ => ?_⟩
    have := hd.two_le
    omega
  | succ b ih =>
    obtain ⟨D,hD,ih⟩ := ih
    have last : ∃ N : ℕ, ∀ i ≥ N, (b+1).Prime → ¬ b+1 ∣ x i := by
      by_contra! all
      obtain ⟨_,_,pr,_⟩ := all 0
      exact no ⟨b+1,pr,fun N => by obtain ⟨i,hi,_,hd⟩ := all N; exact ⟨i,hi,hd⟩⟩
    obtain ⟨N,hN⟩ := last
    let T := (Finset.range (N+1)).sum x
    have sub (i : ℕ) (hi : i ≤ N) : x i ≤ T :=
      Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    refine ⟨max D T, by omega, fun i d hd le dv => ?_⟩
    rcases eq_or_lt_of_le le with rfl | lt
    · have less : i < N := lt_of_not_ge (fun ge => hN i ge hd dv)
      exact ⟨(sub i less.le).trans (le_max_right _ _), (sub _ less).trans (le_max_right _ _)⟩
    · have := ih i d hd (by omega) dv
      omega

lemma Walk.clear_of_departure (w : Walk c x) {L B Y : ℕ}
    (base : x 0 ≤ L)
    (small : ∀ i d, Nat.Prime d → d ≤ B → d ∣ x i → x i ≤ L ∧ x (i+1) ≤ L)
    (big : L < p) (here : p ∣ x n) (goal : p*Y ≤ x (n+1)) :
    Clear c B p Y := by
  intro r hr prime d hd dv
  by_contra! le
  have rpos : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at prime; exact prime.ne_zero rfl)
  have high := big.trans_le (Nat.le_mul_of_pos_right p rpos)
  have unused (i : ℕ) : x i ≠ p*r := by
    intro e
    have dx : d ∣ x i := by rw [e]; exact dv.trans (dvd_mul_left _ _)
    have := (small i d hd le dx).1
    omega
  have g : 1 < Nat.gcd (p*r) (x n) := (w.gt 0).trans
    ((base.trans_lt big).trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega))
      (Nat.dvd_gcd (dvd_mul_right _ _) here)))
  have step := w.least n _ (base.trans_lt high) prime (fun i _ => unused i) g
  exact unused _ (le_antisymm step ((Nat.mul_le_mul_left p hr).trans goal))

theorem Walk.obstructions (w : Walk c x) (no : ¬ Recurs x) (B P : ℕ) :
    ∃ M, ∀ X ≥ M, ∃ p > P, Obstruction c B X p := by
  obtain ⟨L,base,small⟩ := bound_small no B
  obtain ⟨D,_,mid⟩ := bound_small no L
  obtain ⟨M,hM,low⟩ := bound_small no (max P (max L D))
  refine ⟨M,fun X hX => ?_⟩
  obtain ⟨n,p,h⟩ := w.exists_cut (hM.trans hX)
  have large : max P (max L D) < p := by
    by_contra! le
    have := (low n p h.pp le h.atN).2
    exact h.exceeds.not_ge ((this.trans hX).trans (Nat.le_mul_of_pos_left X h.pp.pos))
  refine ⟨p, by omega, h.pp, h.cap n le_rfl p h.pp h.atN,
    w.clear_of_departure base small (by omega) h.atN h.exceeds.le, ?_⟩
  obtain ⟨f,inj,works⟩ := h.matching w (by omega)
  refine ⟨f,inj,fun k => ?_⟩
  obtain ⟨pr,ne,lt,le,elig,t,div,e⟩ := works k
  have fq : L < f k := by
    by_contra! qle
    have := (mid t _ pr qle div).2
    have := Nat.le_mul_of_pos_right p pr.pos
    omega
  exact ⟨pr,ne,lt,le,elig,w.clear_of_departure base small fq div (by rw [e,mul_comm])⟩

theorem Walk.recurs (w : Walk c x) (crit : Criterion c) : Recurs x := by
  by_contra no
  obtain ⟨B,P,good⟩ := crit
  obtain ⟨M,bad⟩ := w.obstructions no B P
  obtain ⟨X,hX,none⟩ := good M
  obtain ⟨p,hp,ob⟩ := bad X hX
  exact none p hp ob

end F02
#print axioms F02.Walk.obstructions
#print axioms F02.Walk.recurs
