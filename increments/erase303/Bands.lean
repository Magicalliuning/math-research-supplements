import Average
/-!
# A residue count localized to one band of digit lengths

Liuning Peng (Magicalliuning), with OpenAI Codex.
The arguments also hold for a finite snapshot of the greedy orbit.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Band303
noncomputable section
open scoped Classical

def attained (S : ℕ → Prop) (n : ℕ) := (Finset.range (10^n)).filter S
def tails (S : ℕ → Prop) (n k : ℕ) := (attained S (n+k)).image (fun x => x%10^n)
def Fails (S : ℕ → Prop) (x : ℕ) : Prop :=
  ∃ d : ℕ, 10^d ≤ x ∧ x < 10^(d+1) ∧ 0 < x%10^d ∧
    ∀ y < x, y%10^d = x%10^d → ¬S y
def failures (S : ℕ → Prop) (n k : ℕ) :=
  (attained S (n+k)).filter (fun x => 10^n ≤ x ∧ Fails S x)
def Guarded (S : ℕ → Prop) : Prop :=
  ∀ m z d : ℕ, 0 < m → 10^d ≤ z → z < 10^(d+1) → S (10^(d+1)*m+z) → S m

/-- Every new terminal residue is paid for by a distinct failed descent
inside these k digit lengths. The representative minimizes the value, not
the index of first appearance. -/
theorem tail_cost {S : ℕ → Prop} (zero : S 0) (n k : ℕ) :
    (tails S n k).card ≤ (attained S n).card + (failures S n k).card := by
  have sub : tails S n k ⊆ attained S n ∪ (failures S n k).image (fun x => x%10^n) := by
    intro r hr
    by_cases old : r ∈ attained S n
    · exact Finset.mem_union_left _ old
    apply Finset.mem_union_right
    obtain ⟨x,hx,xe⟩ := Finset.mem_image.mp hr
    obtain ⟨bound,seen⟩ := Finset.mem_filter.mp hx
    have rlt : r < 10^n := xe ▸ Nat.mod_lt x (by positivity)
    have rs : ¬ S r := fun h => old (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr rlt,h⟩)
    have rp : r ≠ 0 := fun h => rs (h.symm ▸ zero)
    let P := fun z => S z ∧ z%10^n = r
    have ex : ∃ z, P z := ⟨x,seen,xe⟩
    let z := Nat.find ex
    have p : P z := Nat.find_spec ex
    have zx : z ≤ x := Nat.find_min' ex (m:=x) ⟨seen,xe⟩
    have zl : 10^n ≤ z := by
      by_contra! h
      have e := (Nat.mod_eq_of_lt h).symm.trans p.2
      exact rs (e ▸ p.1)
    let d := Nat.log 10 z
    have nd : n ≤ d := Nat.le_log_of_pow_le (by decide) zl
    have zp : 0 < z := lt_of_lt_of_le (by positivity) zl
    have strip : (z%10^d)%10^n = r := (Nat.mod_mod_of_dvd z (pow_dvd_pow 10 nd)).trans p.2
    refine Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (zx.trans_lt (Finset.mem_range.mp bound)),p.1⟩,zl,d,
      Nat.pow_log_le_self 10 zp.ne',Nat.lt_pow_succ_log_self (by decide) _,?_,?_⟩,p.2⟩
    · by_contra! h
      rw [show z%10^d = 0 by omega,Nat.zero_mod] at strip
      exact rp strip.symm
    intro y hy ey sy
    have r' : y%10^n = r := by
      rw [←Nat.mod_mod_of_dvd y (pow_dvd_pow 10 nd),ey,strip]
    exact hy.not_ge (Nat.find_min' ex (m:=y) ⟨sy,r'⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_image_le _))

theorem avoid_nine {S : ℕ → Prop} (guard : Guarded S) {m x n : ℕ}
    (hm : 0 < m) (miss : ¬ S m) (seen : S x) :
    x / 10^n ∉ Finset.Ico (10*m+1) (10*m+10) := by
  intro o
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp o
  let z := x-10^(n+1)*m
  have p : 0 < 10^n := by positivity
  have l := (Nat.le_div_iff_mul_le p).mp lo
  have u := (Nat.div_lt_iff_lt_mul p).mp hi
  have low : 10^(n+1)*m+10^n ≤ x := by rw [pow_succ];nlinarith
  have up : x < 10^(n+1)*m+10^(n+1) := by rw [pow_succ];nlinarith
  exact miss (guard m z n hm (by unfold z;omega) (by unfold z;omega)
    (by rw [show 10^(n+1)*m+z=x by unfold z;omega];exact seen))

/-- A missing m excludes the nine quotients 10m+1 through 10m+9,
for each realized low n-digit string, including zero-padded ones. -/
theorem nine_gap {S : ℕ → Prop} (guard : Guarded S) {m k : ℕ}
    (hm : 0 < m) (fit : 10*m+10 ≤ 10^k) (miss : ¬ S m) (n : ℕ) :
    (attained S (n+k)).card ≤ (10^k-9)*(tails S n k).card := by
  let holes := Finset.Ico (10*m+1) (10*m+10)
  let keys := (Finset.range (10^k) \ holes) ×ˢ tails S n k
  have sub : attained S (n+k) ⊆ keys.image (fun z => z.2+10^n*z.1) := by
    intro x hx
    obtain ⟨b,seen⟩ := Finset.mem_filter.mp hx
    have d : x/10^n < 10^k := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      (by rw [←pow_add,Nat.add_comm];exact Finset.mem_range.mp b)
    exact Finset.mem_image.mpr ⟨(x/10^n,x%10^n),Finset.mem_product.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr d,avoid_nine guard hm miss seen⟩,
       Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩,Nat.mod_add_div x _⟩
  have hz : holes ⊆ Finset.range (10^k) := fun _ h =>
    Finset.mem_range.mpr ((Finset.mem_Ico.mp h).2.trans_le fit)
  have hh : holes.card = 9 := by unfold holes;rw [Nat.card_Ico]; omega
  have hk : keys.card = (10^k-9)*(tails S n k).card := by
    unfold keys
    rw [Finset.card_product,Finset.card_sdiff_of_subset hz,Finset.card_range,hh]
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans hk.le)

theorem band_test {S : ℕ → Prop} (zero : S 0) (guard : Guarded S) {m n k : ℕ}
    (hm : 0 < m) (fit : 10*m+10 ≤ 10^k)
    (test : (10^k-9)*((attained S n).card+(failures S n k).card) <
        (attained S (n+k)).card) : S m := by
  by_contra miss
  exact test.not_ge ((nine_gap guard hm fit miss n).trans
    (Nat.mul_le_mul_left _ (tail_cost zero n k)))
end
end Band303
#print axioms Band303.band_test

namespace Band303
open Suffix303
open scoped Classical

/-- The initial table, including 0 for the empty word. No statement
about whether an absent number occurs later is required. -/
def Seen (B x : ℕ) : Prop := x=0 ∨ ∃ j < B, a (j+1) = x

theorem snapshot_guarded (B : ℕ) : Guarded (Seen B) := by
  intro x z d hx lo hi he
  have zp : 0 < z := lt_of_lt_of_le (by positivity) lo
  have dl : (word z).length = d+1 := by
    simp only [word,List.length_reverse]
    have h := (Nat.digits_length_le_iff (by decide : 1 < 10) z).mpr hi
    have l : ¬ (Nat.digits 10 z).length ≤ d := fun t =>
      lo.not_gt ((Nat.digits_length_le_iff (by decide : 1 < 10) z).mp t)
    omega
  rcases he with h|⟨i,bi,h⟩
  · omega
  have e : a (i+1) = appendBlock z x := by rw [appendBlock,dl,h]
  obtain ⟨j,lt,hj⟩ := append_earlier zp hx e
  exact Or.inr ⟨j,lt.trans bi,hj⟩

theorem coverage_at {B n k : ℕ} (test :
    (10^k-9)*((attained (Seen B) n).card+(failures (Seen B) n k).card) <
      (attained (Seen B) (n+k)).card) :
    ∀ m : ℕ, 0 < m → 10*m+10 ≤ 10^k → ∃ j < B, a (j+1) = m := by
  intro m hm fit
  exact (band_test (.inl rfl) (snapshot_guarded B) hm fit test).resolve_left hm.ne'

/-- The same numerical inequality can be checked using a single finite
snapshot per requested width. -/
theorem snapshot_iff : H2 ↔ ∀ k : ℕ, 2 ≤ k → ∃ B n : ℕ,
    (10^k-9)*((attained (Seen B) n).card+(failures (Seen B) n k).card) <
      (attained (Seen B) (n+k)).card := by
  constructor
  · intro full k hk
    have sat (v : ℕ) : ∃ B, ∀ x ≤ v, Seen B x := by
      induction v with
      | zero => exact ⟨0,fun x e => .inl (by omega)⟩
      | succ v ih =>
        obtain ⟨B,h⟩ := ih
        obtain ⟨_|i,_,hi⟩ := full (v+1) (by omega)
        · omega
        refine ⟨B+i+1,?_⟩
        intro x hx
        rcases eq_or_lt_of_le hx with rfl|lt
        · exact .inr ⟨i,by omega,hi⟩
        rcases h x (by omega) with e|⟨j,hj,e⟩
        · exact .inl e
        exact .inr ⟨j,by omega,e⟩
    obtain ⟨B,h⟩ := sat (10^k)
    refine ⟨B,0,?_⟩
    have cap : (attained (Seen B) 0).card ≤ 1 := by
      unfold attained
      exact (Finset.card_filter_le _ _).trans (by simp)
    have eq : attained (Seen B) (0+k) = Finset.range (10^k) := by
      unfold attained
      rw [zero_add,Finset.filter_true_of_mem]
      exact fun x hx => h x (Finset.mem_range.mp hx).le
    have empty : failures (Seen B) 0 k = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨e,_,d,lo,_,_,bad⟩ := Finset.mem_filter.mp hx
      rw [eq] at e
      have r := Nat.mod_lt x (show 0 < 10^d by positivity)
      exact bad _ (r.trans_le lo) (Nat.mod_eq_of_lt r) (h _ (by
        have := Finset.mem_range.mp e
        omega))
    rw [eq,empty,Finset.card_range,Finset.card_empty,add_zero]
    have p : 0 < 10^k := by positivity
    have e := Nat.mul_le_mul_left (10^k-9) cap
    rw [mul_one] at e
    omega
  · intro test m hm
    let k := 10*m+10
    have fit : 10*m+10 ≤ 10^k :=
      (Nat.lt_two_pow_self (n:=k)).le.trans (Nat.pow_le_pow_left (by decide) _)
    obtain ⟨B,n,h⟩ := test k (by unfold k;omega)
    obtain ⟨i,_,hi⟩ := coverage_at h _ hm fit
    exact ⟨i+1,by omega,hi⟩

end Band303
#print axioms Band303.snapshot_guarded
#print axioms Band303.snapshot_iff

namespace Band303
open Suffix303
open scoped Classical
theorem actual_guarded : Guarded values := by
  intro x z d hx lo hi h
  rcases h with z0|⟨i,e⟩
  · have : 0 < 10^d := by positivity
    omega
  rcases snapshot_guarded (i+1) x z d hx lo hi (.inr ⟨i,by omega,e⟩) with
    h0|⟨j,_,hj⟩
  · exact .inl h0
  exact .inr ⟨j,hj⟩

/-- At a window with growth greater than 10^k−1, count only the new
failures whose digit lengths are n+1 through n+k. -/
theorem band_lower {m n k : ℕ} (hm : 0 < m) (fit : 10*m+10 ≤ 10^k)
    (miss : ∀ i, 1 ≤ i → a i ≠ m)
    (high : (10^k-1)*(levels n).card < (levels (n+k)).card) :
    8*(levels (n+k)).card < (10^k)^2 * (failures values n k).card := by
  have absent : ¬values m := by
    rintro (eq|⟨i,e⟩)
    · omega
    exact miss _ (by omega) e
  let D := 10^k
  let U := (levels (n+k)).card
  let A := (levels n).card
  let F := (failures values n k).card
  have lim : U ≤ (D-9)*(A+F) :=
    (nine_gap actual_guarded hm fit absent n).trans
      (Nat.mul_le_mul_left _ (tail_cost (.inl rfl) n k))
  have bd : 9 ≤ D := by unfold D;omega
  have h : (D-1)*A < U := high
  have l : U + 9*(A+F) ≤ D*(A+F) := by
    have e : (D-9)*(A+F) + 9*(A+F) = D*(A+F) := by
      rw [←add_mul,Nat.sub_add_cancel bd]
    omega
  have e : (D-1)*A + A = D*A := by
    rw [←Nat.succ_mul,show (D-1).succ = D by omega]
  have f : 8*A < (D-9)*F := by rw [mul_add] at lim; nlinarith
  have s := Nat.mul_lt_mul_of_pos_left f (show 0 < D by omega)
  have q := Nat.mul_le_mul_left 8 l
  change 8*U < D^2 * F
  nlinarith [
    show D*((D-9)*F)+D*(9*F)=D^2*F by
      rw [←mul_add,←add_mul,Nat.sub_add_cancel bd,pow_two,mul_assoc]]

theorem recurrent_bands {m k : ℕ} (hm : 0 < m) (fit : 10*m+10 ≤ 10^k)
    (miss : ∀ i, 1 ≤ i → a i ≠ m) (N : ℕ) :
    ∃ n ≥ N, 8*(levels (n+k)).card < (10^k)^2*(failures values n k).card := by
  have kp : 0 < k := by
    by_contra! h
    rw [show k=0 by omega,pow_zero] at fit
    omega
  obtain ⟨n,hn,e⟩ := growth k kp N
  have a : (10^k-1)*(levels n).card + (levels n).card = 10^k*(levels n).card := by
    have p : 0 < 10^k := by positivity
    rw [←Nat.succ_mul,show ((10:ℕ)^k-1).succ=(10:ℕ)^k by omega]
  exact ⟨n,hn,band_lower hm fit miss (by omega)⟩
end Band303
#print axioms Band303.recurrent_bands
