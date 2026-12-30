import DirectDyadic
import OMAReductions.R_oeis_a301743_R1

/-!
# A single ratio criterion for the actual values of A301743

Liuning Peng (@Magicalliuning), assisted by OpenAI Codex (GPT-6).
Uses the two independent conditions in DirectDyadic.lean and the
validity and first value theorem by @qxy2003.
-/

namespace Sum301.Dyadic
open OMA.S_oeis_a301743 OMA.R_oeis_a301743_R2
open scoped Classical

noncomputable def hits (a : ℕ → ℕ) (X : ℕ) : ℕ :=
  ((Finset.range X).filter (fun x => ∃ i, a i=x)).card

def Below (F : ℕ → ℕ) : Prop :=
  ∀ L : ℕ, ∃ J, ∀ j ≥ J, 2*L*F (2^j) ≤ L*F (2^(j+1)) + F (2^j)

def Above (F : ℕ → ℕ) : Prop :=
  ∀ L : ℕ, ∃ J, ∀ j ≥ J, L*F (2^(j+1)) ≤ (2*L+1)*F (2^j)

/-- The lower estimate for a single doubling iterates without needing
any upper ratio estimate. -/
theorem lower_chain (F : ℕ → ℕ) (mono : Monotone F) (h : Below F)
    (u L : ℕ) : ∃ J, ∀ j ≥ J, L*2^u*F (2^j) ≤ L*F (2^(j+u)) + F (2^j) := by
  induction u generalizing L with
  | zero => exact ⟨0,fun j _ => by simp⟩
  | succ u ih =>
    obtain ⟨N,hN⟩ := ih (3*L)
    obtain ⟨M,hM⟩ := h (2*2^u*(3*L))
    refine ⟨N+M,?_⟩
    intro j hj
    have a := hN j (by omega)
    have b := hM (j+u) (by omega)
    let X := F (2^j)
    let Y := F (2^(j+u))
    let Z := F (2^(j+u+1))
    rw [←Nat.add_assoc j u 1,pow_succ']
    change L*(2*2^u)*X ≤ L*Z+X
    by_contra! bad
    have yz : Y ≤ Z := mono (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    have zlt : Z < (2*2^u)*X := by
      apply Nat.lt_of_mul_lt_mul_left
      exact (Nat.le_add_right (L*Z) X).trans_lt (by rwa [Nat.mul_assoc L] at bad)
    have h1 : 2*(3*L*Y) ≤ 3*L*Z+X := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2*2^u)
      calc
        2*2^u*(2*(3*L*Y)) = 2*(2*2^u*(3*L))*Y := by ring
        _ ≤ 2*2^u*(3*L)*Z+Y := b
        _ ≤ 2*2^u*(3*L)*Z+2*2^u*X := Nat.add_le_add_left (yz.trans zlt.le) _
        _ = 2*2^u*(3*L*Z+X) := by ring
    change 3*L*2^u*X ≤ 3*L*Y + X at a
    nlinarith only [a,h1,bad]

/-- If one block beats d by half a copy on every sufficiently late
dyadic cutoff, the relative gain over d^r is unbounded. -/
theorem gain (G : ℕ → ℕ) {d : ℕ} (hd : 0 < d) (base : 1 ≤ G 0)
    (more : ∀ r, (2*d+1)*G r ≤ 2*G (r+1)) (r : ℕ) :
    (2*d+r)*d^r ≤ 2*d*G r := by
  induction r with
  | zero => simpa using (Nat.mul_le_mul_left (2*d) base)
  | succ r ih =>
    have small : d^r ≤ G r := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2*d)
      exact (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans ih
    calc
      (2*d+(r+1))*d^(r+1) = d*((2*d+r)*d^r+d^r) := by ring
      _ ≤ d*(2*d*G r+G r) := Nat.mul_le_mul_left _ (Nat.add_le_add ih small)
      _ = d*((2*d+1)*G r) := by ring
      _ ≤ d*(2*G (r+1)) := Nat.mul_le_mul_left _ (more r)
      _ = 2*d*G (r+1) := by ring

/-- Near-maximal lower doubling forces full power-scale growth for
any monotone counting function which is positive by cutoff 2. -/
theorem decimal_growth (F : ℕ → ℕ) (mono : Monotone F) (pos : 1 ≤ F 2)
    (h : Below F) (k : ℕ) (hk : 0 < k) (C : ℕ) :
    ∃ r : ℕ, C*(10^k-1)^r < F (10^(k*r)) := by
  let B := 10^k
  let b := B-1
  have big : 2 ≤ B := le_trans (by decide : 2 ≤ (10:ℕ)) (Nat.le_self_pow hk.ne' _)
  have hb : 0 < b := by unfold b;omega
  obtain ⟨s,_,hs⟩ := crosses hb (show b < B by unfold b;omega)
  let v := s+1
  let d := b^v
  let u := Nat.log 2 (B^v)
  have hd : 0 < d := by unfold d;positivity
  have spec : 2^u ≤ B^v ∧ B^v < 2^(u+1) :=
    (Nat.log_eq_iff (.inr ⟨by decide,by positivity⟩)).mp rfl
  have du : d+1 ≤ 2^u := by
    have t := spec.2
    rw [pow_succ'] at t
    change 10*d ≤ B^v at hs
    omega
  obtain ⟨N,hN⟩ := lower_chain F mono h u 2
  let J := N+1
  let G := fun r : ℕ => F (2^(J+u*r))
  have base : 1 ≤ G 0 := pos.trans (mono (Nat.le_self_pow (by unfold J;omega) _))
  have more (r : ℕ) : (2*d+1)*G r ≤ 2*G (r+1) := by
    have a := hN (J+u*r) (by unfold J;omega)
    have g := Nat.mul_le_mul_right (G r) du
    rw [Nat.add_mul,one_mul] at g
    have next : J+u*(r+1)=J+u*r+u := by ring
    unfold G at *
    rw [next,Nat.add_mul,one_mul,Nat.mul_assoc]
    rw [Nat.mul_assoc] at a
    omega
  let r := 2*d*C*b^J
  refine ⟨J+v*r,?_⟩
  have cut : 2^(J+u*r) ≤ 10^(k*(J+v*r)) := by
    rw [pow_mul (10:ℕ),pow_add 2 J,pow_mul 2 u r,pow_add (10^k) J,pow_mul (10^k) v r]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left big _) (Nat.pow_le_pow_left spec.1 _)
  have g := (gain G hd base more r).trans (Nat.mul_le_mul_left _ (mono cut))
  apply Nat.lt_of_mul_lt_mul_left
  refine lt_of_lt_of_le ?_ g
  have step : r*d^r < (2*d+r)*d^r :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  change 2*d*(C*b^(J+v*r)) < _
  rw [pow_add b J,pow_mul b v r]
  calc
    2*d*(C*(b^J*(b^v)^r)) = r*d^r := by change _ = (2*d*C*b^J)*(b^v)^r;ring
    _ < _ := step

theorem hits_mono (a : ℕ → ℕ) : Monotone (hits a) := by
  intro X Y xy
  exact count_mono (fun x => ∃ i, a i=x) xy

theorem hits_pos {a : ℕ → ℕ} (ha : IsLexEarliest a) : 1 ≤ hits a 2 := by
  have z := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).2
  exact Finset.card_pos.mpr ⟨1,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by decide),0,z⟩⟩

theorem lex_unique {a b : ℕ → ℕ} (ha : IsLexEarliest a) (hb : IsLexEarliest b) :
    a=b := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [ha n,hb n]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨f,hf,e,hx⟩
      exact ⟨f,hf,fun i hi => (e i hi).trans (ih i hi),hx⟩
    · rintro ⟨f,hf,e,hx⟩
      exact ⟨f,hf,fun i hi => (e i hi).trans (ih i hi).symm,hx⟩

theorem all_hits {a : ℕ → ℕ} (hv : ∀ i, 0 < a i) (onto : ∀ m, 0 < m → ∃ i, a i=m)
    {X : ℕ} (pos : 0 < X) : hits a X = X-1 := by
  have eq : ((Finset.range X).filter (fun x => ∃ i, a i=x)) = (Finset.range X).erase 0 := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_erase]
    constructor
    · rintro ⟨l,i,he⟩
      exact ⟨he ▸ (hv i).ne',l⟩
    · rintro ⟨h,l⟩
      exact ⟨l,onto x (Nat.pos_of_ne_zero h)⟩
  unfold hits
  rw [eq,Finset.card_erase_of_mem (Finset.mem_range.mpr pos),Finset.card_range]

/-- Exact test using only the counts of actual values at powers of two.
The two inequalities express convergence of the successive ratio to 2. -/
theorem dyadic_iff {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    (Function.Injective a ∧ (∀ i, 0 < a i) ∧ ∀ m, 0 < m → ∃ i, a i=m) ↔
      Below (hits a) ∧ Above (hits a) := by
  constructor
  · rintro ⟨_,pos,onto⟩
    have h (L : ℕ) : ∃ J, ∀ j ≥ J,
        2*L*hits a (2^j) ≤ L*hits a (2^(j+1))+hits a (2^j) ∧
        L*hits a (2^(j+1)) ≤ (2*L+1)*hits a (2^j) := by
      refine ⟨L,?_⟩
      intro j hj
      have lo : L < 2^j := lt_of_le_of_lt hj (Nat.lt_pow_self (by decide))
      have e : hits a (2^(j+1)) = 2*hits a (2^j)+1 := by
        rw [all_hits pos onto (by positivity),all_hits pos onto (by positivity),pow_succ']
        omega
      have t : L ≤ hits a (2^j) := by rw [all_hits pos onto (by positivity)];omega
      rw [e]
      constructor <;> nlinarith
    exact ⟨fun L => (h L).imp fun _ p j hj => (p j hj).1,
      fun L => (h L).imp fun _ p j hj => (p j hj).2⟩
  · rintro ⟨down,up⟩
    have g : H1 := by
      intro b hb
      rw [lex_unique hb ha]
      exact decimal_growth (hits a) (hits_mono a) (hits_pos ha) down
    have s : H2 := by
      intro b hb
      rw [lex_unique hb ha]
      exact up
    exact OMA.R_oeis_a301743_R2.main g s a ha

end Sum301.Dyadic
