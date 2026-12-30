import Bound

/-!
# Recurrent normalized products and the actual greedy trajectory of A266191

Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
Apache 2.0. Source https://oeis.org/A266191 .
Uses the finite bit test of #392646, the fairness principle from
#344571 and the period law as in #400372. The congruence completion
below appends isolated bits, with the spacing chosen by Euler's theorem.
-/

namespace Odd266.Return
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R1_H1_R1
open OMA.R_oeis_a266191_R1_H1_R1_H1_R1 Odd266.Barrier
open Classical

def Full (u : ℕ) : Prop := ∀ e : ℕ, ∃ i : ℕ, 1 ≤ i ∧ a i = 2^e*u
def ComesBack (p : ℕ) : Prop := ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ prod m = p

/-- Add exactly n isolated ones above a chosen word. Preserve the
bottom k bits and increase the residue modulo q by n. -/
lemma place {b q : ℕ} (hb : IsFibbinary b) (hq : Odd q) (k n : ℕ) :
    ∃ z : ℕ, b+n ≤ z ∧ IsFibbinary z ∧ z ≡ b [MOD 2^k] ∧ z ≡ b+n [MOD q] := by
  induction n with
  | zero => exact ⟨b,by omega,hb,Nat.ModEq.refl _,Nat.ModEq.refl b⟩
  | succ n ih =>
    obtain ⟨z,hz,hf,hlo,hr⟩ := ih
    let j := q.totient * (2*z+k+2)
    have hbig : 2*z+k+2 ≤ j := Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr hq.pos)
    have hgap : 2*z < 2^j := lt_trans (by omega) (Nat.lt_two_pow_self (n:=j))
    have hd : 2^k ∣ 2^j := pow_dvd_pow 2 (by omega)
    have h1 : 2^j ≡ 1 [MOD q] := by
      unfold j
      rw [pow_mul]
      simpa using (Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hq)).pow (2*z+k+2)
    have hf' := fib_join hf (show IsFibbinary 1 by unfold IsFibbinary;decide) hgap
    rw [mul_one] at hf'
    refine ⟨z + 2^j,by omega,hf',?_,?_⟩
    · simpa only [add_zero] using hlo.add (Nat.modEq_zero_iff_dvd.mpr hd)
    · rw [← add_assoc]
      exact hr.add h1

/-- Complete any passing binary suffix to a full multiplier in an
arbitrary residue modulo any odd d. There is no coprimality condition
between the normalized product p and d. -/
theorem complete {p u k d : ℕ} (hp : Odd p) (hu : Odd u) (hk : 1 ≤ k) (hd : Odd d)
    (hf : IsFibbinary (u*p % 2^k)) (r L : ℕ) :
    ∃ y : ℕ, Odd y ∧ L < y ∧ y ≡ u [MOD 2^k] ∧ y ≡ r [MOD d] ∧ IsFibbinary (y*p) := by
  let b := u*p % 2^k
  let q := d*p
  have hq : Odd q := hd.mul hp
  let n := r*p + (b+L*p+1)*q - b
  have ht : b+L*p+1 ≤ (b+L*p+1)*q := Nat.le_mul_of_pos_right _ hq.pos
  have he : b+n = r*p + (b+L*p+1)*q := by unfold n;omega
  obtain ⟨z,hz,hf',hl,hr⟩ := place hf hq k n
  change b+n ≤ z at hz
  change z ≡ b+n [MOD q] at hr
  rw [he] at hr hz
  have hmod : z ≡ r*p [MOD d*p] := hr.trans (by
    change (r*p + (b+L*p+1)*q) % q = r*p % q
    rw [Nat.add_mul_mod_self_right])
  have hdiv : p ∣ z := by
    have hm := hmod.of_dvd (show p ∣ d*p from dvd_mul_left _ _)
    exact Nat.modEq_zero_iff_dvd.mp (hm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)))
  obtain ⟨y,hy⟩ := hdiv
  rw [mul_comm p] at hy
  subst z
  have hlow : y ≡ u [MOD 2^k] := by
    have hh : y*p ≡ u*p [MOD 2^k] := hl.trans (by
      change (u*p % 2^k) % 2^k = u*p % 2^k
      rw [Nat.mod_mod])
    exact Nat.ModEq.cancel_right_of_coprime
      (Nat.Coprime.pow_right k (Nat.coprime_two_right.mpr hp)).symm hh
  have hodd : Odd y := Nat.odd_iff.mpr
    ((show y%2 = u%2 from hlow.of_dvd (show 2 ∣ 2^k from dvd_pow_self 2 (by omega))).trans (Nat.odd_iff.mp hu))
  refine ⟨y,hodd,Nat.lt_of_mul_lt_mul_right (by omega : L*p < y*p),hlow,?_,hf'⟩
  change y*p % (d*p) = r*p % (d*p) at hmod
  rw [Nat.mul_mod_mul_right,Nat.mul_mod_mul_right] at hmod
  exact Nat.mul_right_cancel hp.pos hmod

lemma above (M : ℕ) : ∃ B, ∀ m : ℕ, B ≤ m → M < a (m+4) := by
  induction M with
  | zero => exact ⟨0,fun m _ => (choice_spec m).1⟩
  | succ M ih =>
    obtain ⟨B,hB⟩ := ih
    by_cases h : ∃ i, a (i+4) = M+1
    · obtain ⟨i,hi⟩ := h
      refine ⟨B+i+1,fun m hm => ?_⟩
      have hne : a (i+4) ≠ a (m+4) := ordered (i:=i+2) (j:=m+2) (by omega)
      have := hB m (by omega)
      omega
    · push Not at h
      refine ⟨B,fun m hm => ?_⟩
      have hh := hB m hm
      have := h m
      omega

theorem full_of_product {p y : ℕ} (h : ComesBack p) (hy : Odd y)
    (hf : IsFibbinary (y*p)) : Full y := by
  intro e
  obtain ⟨B,hB⟩ := above (2^e*y)
  obtain ⟨m,hm,hp⟩ := h B
  have hf' : IsFibbinary ((2^e*y)*prod m) := by
    rw [hp,mul_assoc,mul_comm (2^e),fib_scale]
    exact hf
  exact occurs (cheaper (Nat.mul_pos (by positivity) hy.pos) (hB _ hm) hf')

/-- A finite collection of possible products can be replaced by a
single returning product while retaining any predicate on it. -/
lemma extract (f : ℕ → ℕ) (hf : ∀ m, 0 < f m) {P : ℕ → Prop} {T : ℕ}
    (h : ∀ B, ∃ m : ℕ, B ≤ m ∧ f m ≤ T ∧ P (f m)) :
    ∃ p, p ≤ T ∧ P p ∧ (∀ B : ℕ, ∃ m, B ≤ m ∧ f m = p) := by
  induction T with
  | zero =>
    obtain ⟨m,_,hm,_⟩ := h 0
    have := hf m
    omega
  | succ T ih =>
    by_cases hback : ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ f m = T+1 ∧ P (f m)
    · obtain ⟨m,_,hm,hP⟩ := hback 0
      refine ⟨T+1,le_rfl,hm ▸ hP,fun B => ?_⟩
      obtain ⟨j,hj,hj',_⟩ := hback B
      exact ⟨j,hj,hj'⟩
    · push Not at hback
      obtain ⟨B,hB⟩ := hback
      have hh : ∀ D, ∃ m : ℕ, D ≤ m ∧ f m ≤ T ∧ P (f m) := by
        intro D
        obtain ⟨m,hm,hp,hP⟩ := h (B+D)
        have hne : f m ≠ T+1 := fun he => hB m (by omega) he hP
        exact ⟨m,by omega,by omega,hP⟩
      obtain ⟨p,hp,hP,hr⟩ := ih hh
      exact ⟨p,by omega,hP,hr⟩

theorem lift {T u k : ℕ} (hu : Odd u) (hk : 1 ≤ k)
    (h : ∀ B, ∃ m : ℕ, B ≤ m ∧ prod m ≤ T ∧ IsFibbinary (u*prod m % 2^k)) :
    ∃ p, p ≤ T ∧ ComesBack p ∧ ∀ d, Odd d → ∀ r L : ℕ,
      ∃ y, Odd y ∧ L < y ∧ y ≡ u [MOD 2^k] ∧ y ≡ r [MOD d] ∧
        IsFibbinary (y*p) ∧ Full y := by
  obtain ⟨p,hp,hf,hr⟩ := extract prod ppos (P:=fun p => IsFibbinary (u*p % 2^k)) h
  change ComesBack p at hr
  obtain ⟨m,_,he⟩ := hr 0
  have ho : Odd p := he ▸ (show Odd (prod m) from
    core_odd (Nat.mul_pos (positive m) (positive (m+1))))
  refine ⟨p,hp,hr,fun d hd r L => ?_⟩
  obtain ⟨y,hy,hl,hm,hm',hfy⟩ := complete ho hu hk hd hf r L
  exact ⟨y,hy,hl,hm,hm',hfy,full_of_product hr hy hfy⟩


lemma pair (m : ℕ) : prod m = c (m+2)*c (m+3) := core_mul (positive m) (positive (m+1))

lemma recurring_input {x : ℕ} (h : ∀ B : ℕ, ∃ i : ℕ, B ≤ i ∧ c i = x) : Full x := by
  intro j
  obtain ⟨B,hB⟩ := above (2^j*x)
  obtain ⟨i,hi,hx⟩ := h (B+4)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 4 ≤ i)
  have hlt := hB m (by omega)
  rw [← rep (m+4),hx] at hlt
  have hl := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_mul_lt_mul_right hlt)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le' hl.le
  have he := rep (m+4)
  rw [hx,hk,pow_add,mul_assoc] at he
  have hpos : 0 < x := hx ▸ (odd (i:=m+4) (by omega)).pos
  apply occurs (n:=m+1)
  apply core_mem _ _ k (by positivity)
  rw [he]
  exact from_terms (by omega) (by omega)

/-- A fixed product returning in actual windows forces a full ray
of each color. For the output color any compatible odd core works.
The input pair supplies the other color. -/
theorem seeds {p : ℕ} (hr : ComesBack p) :
    ∀ r : ℕ, r = 1 ∨ r = 3 → ∃ x, x%4 = r ∧ Full x := by
  intro r hR
  by_cases he : p%4 = r
  · obtain ⟨m,_,hm⟩ := hr 0
    refine ⟨c (m+4),by rw [same_color,hm,he],full_of_product hr (odd (by omega)) ?_⟩
    rw [← hm]
    exact win_test m
  let idx := fun m => if c (m+2)%4 = r then m+2 else m+3
  have hi (m : ℕ) : m+2 ≤ idx m := by unfold idx;split <;> omega
  have hpos (m : ℕ) : 0 < c (idx m) := (odd (by have := hi m;omega)).pos
  have h : ∀ B : ℕ, ∃ m, B ≤ m ∧ c (idx m) ≤ p ∧ c (idx m)%4=r := by
    intro B
    obtain ⟨m,hm,hp⟩ := hr B
    have hp' := residue m
    change prod m%4 = _ at hp'
    rw [hp] at hp'
    have ha := (pattern m).1
    have hb := (pattern m).2
    change c (m+2)%4 = _ at ha
    change c (m+3)%4 = _ at hb
    refine ⟨m,hm,?_,?_⟩
    · rw [← hp,pair]
      unfold idx
      split
      · exact Nat.le_mul_of_pos_right _ (odd (by omega)).pos
      · exact Nat.le_mul_of_pos_left _ (odd (by omega)).pos
    · unfold idx
      split_ifs at * <;> omega
  obtain ⟨x,_,hx,hret⟩ := extract (fun m => c (idx m)) hpos (P:=fun u => u%4=r) h
  refine ⟨x,hx,recurring_input ?_⟩
  intro B
  obtain ⟨m,hm,hx⟩ := hret B
  exact ⟨idx m,by have := hi m;omega,hx⟩

/-- Sufficient for the exact even-level seed target R1.H1.R2.H1
of #401195. The bounded-pair assumption remains open. -/
theorem both_of_bounded_pair
    (h : ∃ T : ℕ, ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ prod m ≤ T) :
    ∀ r : ℕ, r = 1 ∨ r = 3 → ∃ x : ℕ, x%4 = r ∧
      ∀ e : ℕ, ∃ i : ℕ, 1 ≤ i ∧ a i = 2^(e+1)*x := by
  obtain ⟨T,hT⟩ := h
  obtain ⟨p,_,_,hr⟩ := extract prod ppos (T:=T) (P:=fun _ => True) (by
    intro B
    obtain ⟨m,hm,hp⟩ := hT B
    exact ⟨m,hm,hp,trivial⟩)
  intro r hR
  obtain ⟨x,hx,hf⟩ := seeds (p:=p) hr r hR
  exact ⟨x,hx,fun e => hf (e+1)⟩

/-- With bounded class-1 cores, one arbitrarily late small class-3
core suffices to give a returning mixed pair. The class-1 neighbor
is taken on the correct side according to the phase. -/
lemma mixed_windows {M V : ℕ} (hM : ∀ k : ℕ, c (3*k+2) ≤ M)
    (hV : ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ 2 ≤ n ∧ n%3 ≠ 2 ∧ c n ≤ V) :
    ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ prod m ≤ M*V ∧ IsFibbinary (3*prod m % 2^2) := by
  intro B
  obtain ⟨n,hn,_,hph,hv⟩ := hV (B+4)
  have ht (m : ℕ) (hm : m%3 ≠ 1) : IsFibbinary (3*prod m % 2^2) := by
    have hg := residue m
    rw [if_neg hm] at hg
    change prod m % 4 = 3 at hg
    rw [show (2:ℕ)^2=4 by rfl,Nat.mul_mod,hg]
    unfold IsFibbinary
    decide
  rcases (show n%3=0 ∨ n%3=1 by omega) with h|h
  · refine ⟨n-3,by omega,?_,ht _ (by omega)⟩
    rw [pair,show n-3+3=n by omega,show n-3+2=3*((n-3)/3)+2 by omega]
    exact Nat.mul_le_mul (hM _) hv
  · refine ⟨n-2,by omega,?_,ht _ (by omega)⟩
    rw [pair,show n-2+2=n by omega,show n-2+3=3*(n/3)+2 by omega,mul_comm]
    exact Nat.mul_le_mul (hM _) hv

/-- On the branch where class 1 is bounded, the literal second
finite-liminf target from R1.H1.R2.H1.R1 is equivalent to full
class-3 rays in every odd congruence class, arbitrarily far out.
All sufficiently separated shifted copies of each witness work too. -/
theorem class_three_iff {M : ℕ} (hM : ∀ k : ℕ, (a (3*k+2)).divMaxPow 2 ≤ M) :
    (∃ V : ℕ, ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ 2 ≤ n ∧ n%3 ≠ 2 ∧ (a n).divMaxPow 2 ≤ V) ↔
    (∀ d : ℕ, Odd d → ∀ r L : ℕ, ∃ y : ℕ,
      y%4=3 ∧ y%d=r%d ∧ L < y ∧ Full y ∧
      ∃ K : ℕ, ∀ k : ℕ, K ≤ k → Full ((2^k+1)*y)) := by
  constructor
  · rintro ⟨V,hV⟩
    obtain ⟨p,_,hr,hp⟩ := lift (u:=3) (k:=2) (by decide) (by decide) (mixed_windows hM hV)
    intro d hd r L
    obtain ⟨y,ho,hl,hy,hyr,hf,ha⟩ := hp d hd r L
    refine ⟨y,hy,hyr,hl,ha,2*(y*p)+2,?_⟩
    intro k hk
    have hg : 2*(y*p) < 2^k := lt_trans (by omega) (Nat.lt_two_pow_self (n:=k))
    have he : Even (2^k) := even_two.pow_of_ne_zero (by omega)
    apply full_of_product hr ((he.add_odd (by decide : Odd 1)).mul ho)
    rw [show (2^k+1)*y*p = y*p+2^k*(y*p) by ring]
    exact fib_join hf hf hg
  · intro h
    obtain ⟨y,hy,_,_,ha,_⟩ := h 1 (by decide) 0 0
    have ho : Odd y := Nat.odd_iff.mpr (by omega)
    refine ⟨y,fun B => ?_⟩
    let s := (terms B).toFinset.sup id
    obtain ⟨i,hi,he⟩ := ha s
    have hbig : s < a i := by
      rw [he]
      exact (Nat.lt_two_pow_self (n:=s)).trans_le (Nat.le_mul_of_pos_right _ ho.pos)
    have hi' : B+3 < i := by
      by_contra! hle
      exact hbig.not_ge (Finset.le_sup (f:=id) (List.mem_toFinset.mpr (from_terms hi hle)))
    have hc := core_unique he ho
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ i)
    have hpat := (pattern m).1
    rw [hc,hy] at hpat
    exact ⟨m+2,by omega,by omega,by split_ifs at hpat <;> omega,hc.le⟩

end Odd266.Return

#print axioms Odd266.Return.place
#print axioms Odd266.Return.complete
#print axioms Odd266.Return.above
#print axioms Odd266.Return.full_of_product
#print axioms Odd266.Return.extract
#print axioms Odd266.Return.lift
#print axioms Odd266.Return.pair
#print axioms Odd266.Return.recurring_input
#print axioms Odd266.Return.seeds
#print axioms Odd266.Return.both_of_bounded_pair
#print axioms Odd266.Return.mixed_windows
#print axioms Odd266.Return.class_three_iff
