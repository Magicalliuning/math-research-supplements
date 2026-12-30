import Bound

/-!
# A266191. Actual size compared to the previous three terms
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
Local doubling is known from UnconditionalLocalGrowthAndForbiddenGraph.
Here we maximize directly over previously compatible values after the
outgoing term has entered, without using the global subset-sum bound.
-/

namespace Odd266.Local
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R1_H1_R1
open OMA.R_oeis_a266191_R1_H1_R1_H1_R1 Odd266.Barrier
open Classical

lemma local_double (m : ℕ) :
    ∃ j : ℕ, m+1 ≤ j ∧ j ≤ m+3 ∧ a (m+4) ≤ 2 * a j := by
  by_cases h : m < 3
  · obtain ⟨j,hj,hb,_,ha⟩ := witness m
    by_cases hh : m+1 ≤ j
    · exact ⟨j,hh,hb,ha⟩
    refine ⟨m+1,le_rfl,by omega,ha.trans (Nat.mul_le_mul_left 2 ?_)⟩
    rcases (show (j=1 ∧ m=1) ∨ (j=1 ∧ m=2) ∨ (j=2 ∧ m=2) by omega) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [show a 1 = 1 by rfl,two,three]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ m)
  let T := (terms (i+3)).toFinset.filter (fun x => 0 < x ∧ x ∉ terms i ∧
    IsFibbinary (x * (a (i+5)*a (i+6))))
  have ht : T.Nonempty := by
    refine ⟨a (i+4),Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (from_terms (by omega)
      (by omega)),(choice_spec i).1,(choice_spec i).2.1,?_⟩⟩
    rw [show a (i+4)*(a (i+5)*a (i+6)) = a (i+6)*a (i+5)*a (i+4) by ring]
    exact (choice_spec (i+2)).2.2
  let x := T.max' ht
  have hmem : x ∈ T := T.max'_mem ht
  obtain ⟨hx,hp,hn,hf⟩ := Finset.mem_filter.mp hmem
  have hd : IsFibbinary ((2*x)*(a (i+5)*a (i+6))) := by rw [mul_assoc,fib_double];exact hf
  have hnm : 2*x ∉ terms (i+3) := by
    intro he
    have hbig : 2*x ∈ T := Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr he,by omega,fun h' => hn (down i x hp h'),hd⟩
    have he' : 2*x ≤ x := Finset.le_max' T _ hbig
    omega
  have ha := (winner (by omega : 0 < 2*x) hnm hd).2
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
  have hj' : j < i+3+3 := by rwa [← len]
  have hev : a (j+1) = x := (at_index hj).trans he
  have hj1 : i+3+1 ≤ j+1 := by
    by_contra! hlt
    exact hn (hev ▸ from_terms (m:=i) (i:=j+1) (by omega) (by omega))
  exact ⟨j+1,hj1,by omega,by rwa [hev]⟩

def bits (x : ℕ) := Nat.log 2 x + 1
noncomputable def b (i : ℕ) := bits (a i)
noncomputable def u (i : ℕ) := bits (c i)

lemma bit_le {x t : ℕ} (hx : x < 2^t) (ht : 1 ≤ t) : bits x ≤ t := by
  by_cases h : x=0
  · simp [h,bits,ht]
  exact Nat.log_lt_of_lt_pow h hx

lemma mul_bits (x y : ℕ) : bits (x*y) ≤ bits x + bits y := by
  have hx : x < 2^bits x := Nat.lt_pow_succ_log_self (by decide) _
  have hy : y < 2^bits y := Nat.lt_pow_succ_log_self (by decide) _
  apply bit_le _ (by unfold bits;omega)
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt hx hy

lemma bit_rep {i : ℕ} (hi : 1 ≤ i) : b i = e i + u i := by
  have hpos := (odd hi).pos
  have hh (n : ℕ) : bits (2^n*c i) = n+u i := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      unfold bits at ih ⊢
      rw [pow_succ',show 2*2^n*c i = (2^n*c i)*2 by ring,
        Nat.log_mul_base (by decide) (by positivity)]
      omega
  unfold b
  rw [← rep i]
  exact hh _

lemma bit_growth (m : ℕ) : b (m+4) ≤ max (b (m+1)) (max (b (m+2)) (b (m+3))) + 1 := by
  obtain ⟨j,hj,hb,ha⟩ := local_double m
  have hp := posit (i:=j) (by omega)
  have hh := Nat.log_mono_right (b:=2) ha
  rw [mul_comm,Nat.log_mul_base (by decide) (by positivity)] at hh
  have hl : b (m+4) ≤ b j + 1 := by unfold b bits;omega
  rcases (show j=m+1 ∨ j=m+2 ∨ j=m+3 by omega) with rfl|rfl|rfl <;> omega



-- As in Bound.prior_odd, keeping the exact code for the earlier value.
theorem prior_exact {m : ℕ} (h : 4 * c (m+4) * prod m < 2^e (m+4)) :
    ∃ w ∈ colors m (c (m+4)%4), a (m+4) < 2*w ∧ w = (2^(e (m+4)-1)+1)*c (m+4) := by
  let u := c (m+4)
  let p := prod m
  have hu : Odd u := odd (by omega)
  have hu0 := hu.pos
  have hp : 0 < p := ppos _
  have hm : 4 ≤ 4*u*p := by rw [mul_assoc];exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hu0 hp)
  have h3 : 2 ≤ e (m+4) := by
    by_contra! hlt
    have hh : 2^e (m+4) ≤ 2^1 := Nat.pow_le_pow_right (by decide) (by omega)
    change 4*u*p < _ at h
    omega
  let t := e (m+4)-1
  have he : e (m+4) = t+1 := by unfold t;omega
  have hgap : 2*(u*p) < 2^t := by
    change 4*u*p < _ at h
    rw [he,pow_succ,mul_assoc] at h
    omega
  have ht : 2 ≤ t := by
    have hh : 1 ≤ u*p := Nat.mul_pos hu0 hp
    by_contra! hl
    have : 2^t ≤ 2^1 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let w := (2^t+1)*u
  have hw : w < a (m+4) := by
    have hlt : 1 < 2^t := Nat.one_lt_pow (by omega) (by decide)
    rw [← rep (m+4),he,pow_succ]
    exact Nat.mul_lt_mul_of_pos_right (by omega : 2^t+1 < 2^t*2) hu0
  have hmod : w%4 = u%4 := by
    have hd : 4 ∣ 2^t := pow_dvd_pow 2 ht
    obtain ⟨b,hb⟩ := hd
    unfold w
    rw [hb,add_mul,one_mul,mul_assoc,Nat.mul_add_mod_self_left]
  have ho : Odd w := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hu;omega)
  have hf : IsFibbinary (w*prod m) := by
    have hf0 := win_test m
    rw [show w*prod m = u*p + 2^t*(u*p) by change (2^t+1)*u*p=_;ring]
    exact fib_join hf0 hf0 hgap
  refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr (cheaper ho.pos hw hf),ho⟩,hmod⟩,?_,rfl⟩
  have hh : a (m+4) = (2^t*2)*u := by rw [← rep (m+4),he,pow_succ]
  unfold w
  rw [hh]
  nlinarith


end Odd266.Local

/-!
# An absolute-constant charge to the binary lengths of actual odd values

Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
Source https://oeis.org/A266191 . Apache 2.0.
-/
namespace Odd266.Local
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R1_H1_R1
open OMA.R_oeis_a266191_R1_H1_R1_H1_R1 Odd266.Barrier
open Classical

noncomputable def stock (N t : ℕ) := (inventory N).filter (fun x => t ≤ bits x)
noncomputable def mass (N t : ℕ) := ∑ x ∈ stock N t, bits x

def code (w : ℕ) : Finset ℕ :=
  let E := Finset.range (8*bits w)
  E.image (fun e => 2^e*w) ∪ E.image (fun e => 2^e*(w/(2^(e-1)+1)))

noncomputable def pool (N t : ℕ) := (stock N t).biUnion code

lemma pool_card (N t : ℕ) : (pool N t).card ≤ 16 * mass N t := by
  have hb (w : ℕ) : (code w).card ≤ 16 * bits w := by
    unfold code
    dsimp only
    apply (Finset.card_union_le _ _).trans
    apply (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans
    rw [Finset.card_range]
    omega
  unfold pool mass
  rw [Finset.mul_sum]
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun w _ => hb w))

lemma ordinary {N t i : ℕ} (hi : 1 ≤ i) (hN : i ≤ N+3)
    (hu : t ≤ u i) (he : e i < 8*u i) : a i ∈ pool N t := by
  apply Finset.mem_biUnion.mpr
  refine ⟨c i,Finset.mem_filter.mpr ⟨in_stock hi hN,hu⟩,Finset.mem_union.mpr (.inl ?_)⟩
  exact Finset.mem_image.mpr ⟨e i,Finset.mem_range.mpr he,rep i⟩

lemma copy_code {N t m : ℕ} (hm : m<N) (ht : 1 ≤ t) (hb : 8*t < b (m+4))
    (he : 4*c (m+4)*prod m < 2^e (m+4)) : a (m+4) ∈ pool N t := by
  obtain ⟨w,hw,hl,hwc⟩ := prior_exact he
  have hmem := stock_mono hm.le (Finset.mem_filter.mp hw).1
  have hp : 0 < w := (Finset.mem_filter.mp hmem).2.pos
  have hg := Nat.log_mono_right (b:=2) hl.le
  rw [mul_comm,Nat.log_mul_base (by decide) (by positivity)] at hg
  have hlen : b (m+4) ≤ bits w+1 := by unfold b bits; omega
  have hrep := bit_rep (i:=m+4) (by omega)
  have he' : e (m+4) < 8*bits w := by omega
  apply Finset.mem_biUnion.mpr
  refine ⟨w,Finset.mem_filter.mpr ⟨hmem,by omega⟩,Finset.mem_union.mpr (.inr ?_)⟩
  apply Finset.mem_image.mpr
  refine ⟨e (m+4),Finset.mem_range.mpr he',?_⟩
  rw [hwc,Nat.mul_div_cancel_left _ (by positivity),rep]

lemma tiny {N t i : ℕ} (hi : 1 ≤ i) (hN : i ≤ N+3)
    (h : a i ∉ pool N t) : 8*u i ≤ max (8*t) (b i) := by
  by_cases hu : t ≤ u i
  · have he : 8*u i ≤ e i := le_of_not_gt (fun hl => h (ordinary hi hN hu hl))
    have := bit_rep hi
    omega
  · omega

/-- A very large actual term either has an encoding in this three-term
window or follows a term that was even larger by at least four bits. -/
lemma big_drop {N t m : ℕ} (hm : m<N) (ht : 1 ≤ t)
    (hb : 8*t < b (m+4))
    (h₁ : a (m+2) ∉ pool N t) (h₂ : a (m+3) ∉ pool N t) (h₃ : a (m+4) ∉ pool N t) :
    b (m+4)+4 ≤ max (b (m+2)) (b (m+3)) := by
  have h₀ : 2^e (m+4) ≤ 4*c (m+4)*prod m := by
    exact le_of_not_gt (fun hl => h₃ (copy_code hm ht hb hl))
  have hprod : prod m = c (m+2)*c (m+3) := core_mul (positive m) (positive (m+1))
  rw [hprod] at h₀
  have he := Nat.le_log_of_pow_le (by decide : 1<2) h₀
  have h4 : bits 4 = 3 := by decide
  have hmul := mul_bits (4*c (m+4)) (c (m+2)*c (m+3))
  have hleft := mul_bits 4 (c (m+4))
  have hright := mul_bits (c (m+2)) (c (m+3))
  have hrep := bit_rep (i:=m+4) (by omega)
  have ha := tiny (by omega) (by omega) h₁
  have hc := tiny (by omega) (by omega) h₂
  have hd := tiny (by omega) (by omega) h₃
  have he' : e (m+4) < bits (4*c (m+4)*(c (m+2)*c (m+3))) := Nat.lt_succ_of_le he
  unfold u at ha hc hd hrep
  omega

/-- A bit of height ceases to contribute when it passes below threshold.
An older entry carries a one-bit penalty for each step of age. -/
noncomputable def height (t m : ℕ) :=
  max (b (m+1)-(8*t+2)) (max (b (m+2)-(8*t+1)) (b (m+3)-8*t))

noncomputable def big (t i : ℕ) : ℕ := if 8*t < b i then 1 else 0
noncomputable def mark (N t i : ℕ) : ℕ := if a i ∈ pool N t then 1 else 0

theorem account {N t m : ℕ} (ht : 1 ≤ t) (hm : m<N) :
    height t (m+1) + big t (m+4) ≤ height t m +
      4 * (mark N t (m+2) + mark N t (m+3) + mark N t (m+4)) := by
  have hs := bit_growth m
  have hd := big_drop hm ht
  unfold height
  change max (b (m+2)-(8*t+2)) (max (b (m+3)-(8*t+1)) (b (m+4)-8*t)) + _ ≤ _
  have hg : max (b (m+2)-(8*t+2)) (max (b (m+3)-(8*t+1)) (b (m+4)-8*t)) ≤
      max (b (m+1)-(8*t+2)) (max (b (m+2)-(8*t+1)) (b (m+3)-8*t)) + 3 := by omega
  by_cases h : 1 ≤ mark N t (m+2) + mark N t (m+3) + mark N t (m+4)
  · unfold big;split <;> omega
  have hno (i : ℕ) (hh : mark N t i = 0) : a i ∉ pool N t := by
    intro hin
    simp [mark,hin] at hh
  unfold big
  split
  · rename_i hx
    have := hd hx (hno _ (by omega)) (hno _ (by omega)) (hno _ (by omega))
    omega
  · omega

end Odd266.Local

namespace Odd266.Local
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R1_H1_R1
open OMA.R_oeis_a266191_R1_H1_R1_H1_R1 Odd266.Barrier
open Classical

lemma marks (N t n s : ℕ) :
    (∑ m ∈ Finset.range n, mark N t (m+s+2)) ≤ (pool N t).card := by
  let A := (Finset.range n).filter (fun m => a (m+s+2) ∈ pool N t)
  have he : (∑ m ∈ Finset.range n, mark N t (m+s+2)) = A.card := by
    calc
      _ = ∑ _m ∈ A, (1:ℕ) := by unfold A mark;rw [Finset.sum_filter]
      _ = _ := by simp
  rw [he]
  apply Finset.card_le_card_of_injOn (fun m => a (m+s+2))
  · exact fun _ h => (Finset.mem_filter.mp h).2
  · intro i _ j _ h
    have he : i+s=j+s := injective_shift h
    omega

theorem tall (N t : ℕ) (ht : 1 ≤ t) :
    (∑ m ∈ Finset.range N, big t (m+4)) ≤ 12 * (pool N t).card := by
  let cost (m : ℕ) := mark N t (m+2)+mark N t (m+3)+mark N t (m+4)
  have hsum (n : ℕ) (hn : n ≤ N) :
      height t n + (∑ m ∈ Finset.range n, big t (m+4)) ≤ 4 * ∑ m ∈ Finset.range n, cost m := by
    induction n with
    | zero =>
      have he : height t 0 = 0 := by
        have h1 : b 1 = 1 := by unfold b;rw [show a 1=1 by rfl];decide
        have h2 : b 2 = 2 := by unfold b;rw [two];decide
        have h3 : b 3 = 2 := by unfold b;rw [three];decide
        change max (b 1-(8*t+2)) (max (b 2-(8*t+1)) (b 3-8*t))=0
        omega
      simp [he]
    | succ n ih =>
      have hh : height t (n+1) + big t (n+4) ≤ height t n + 4 * cost n := account ht hn
      have hi := ih (by omega)
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      omega
  have hh := hsum N le_rfl
  unfold cost at hh
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hh
  have h1 : (∑ m ∈ Finset.range N, mark N t (m+2)) ≤ (pool N t).card := marks N t N 0
  have h2 : (∑ m ∈ Finset.range N, mark N t (m+3)) ≤ (pool N t).card := marks N t N 1
  have h3 : (∑ m ∈ Finset.range N, mark N t (m+4)) ≤ (pool N t).card := marks N t N 2
  omega

lemma big_sum (N t : ℕ) (ht : 1 ≤ t) :
    (∑ m ∈ Finset.range (N+2), big t (m+2)) ≤ 12 * (pool N t).card := by
  rw [add_comm N 2,Finset.sum_range_add]
  have h2 : b 2 = 2 := by unfold b;rw [two];decide
  have h3 : b 3 = 2 := by unfold b;rw [three];decide
  have hz : (∑ m ∈ Finset.range 2, big t (m+2)) = 0 := by
    rw [Finset.sum_range_succ,Finset.sum_range_one]
    change big t 2 + big t 3 = 0
    unfold big;split_ifs <;> omega
  rw [hz,zero_add]
  simp_rw [show ∀ i : ℕ, 2+i+2=i+4 from fun i => by omega]
  exact tall N t ht

noncomputable def visits (N t : ℕ) :=
  (Finset.range (N+2)).filter (fun m => t ≤ u (m+2))

/-- Absolute constant. No relation between time N and bit threshold t.
Each actual odd value is counted exactly once on the right. -/
theorem core_count (N t : ℕ) (ht : 1 ≤ t) :
    (visits N t).card ≤ 208 * mass N t := by
  have h : (visits N t).card ≤
      ∑ m ∈ Finset.range (N+2), (big t (m+2) + mark N t (m+2)) := by
    have he : (visits N t).card = ∑ _m ∈ visits N t, (1:ℕ) := by simp
    rw [he]
    unfold visits
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro m hm
    have hn := Finset.mem_range.mp hm
    by_cases hu : t ≤ u (m+2)
    · rw [if_pos hu]
      by_cases hh : 8*t < b (m+2)
      · unfold big;rw [if_pos hh];omega
      have hr := bit_rep (i:=m+2) (by omega)
      have htag := ordinary (N:=N) (by omega) (by omega) hu (by omega)
      unfold mark;rw [if_pos htag];omega
    · rw [if_neg hu];omega
  rw [Finset.sum_add_distrib] at h
  have hbig := big_sum N t ht
  have hmark : (∑ m ∈ Finset.range (N+2), mark N t (m+2)) ≤ (pool N t).card := marks N t (N+2) 0
  have hc := pool_card N t
  omega

theorem valuation_count (N t : ℕ) (ht : 1 ≤ t) :
    ((Finset.range (N+2)).filter (fun m => 8*t ≤ e (m+2))).card ≤ 192 * mass N t := by
  let S := (Finset.range (N+2)).filter (fun m => 8*t ≤ e (m+2))
  have h : S.card ≤ ∑ m ∈ Finset.range (N+2), big t (m+2) := by
    have he : S.card = ∑ _m ∈ S, (1:ℕ) := by simp
    rw [he]
    unfold S
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro m _
    have hr := bit_rep (i:=m+2) (by omega)
    have hu : 1 ≤ u (m+2) := by unfold u bits;omega
    unfold big;split_ifs <;> omega
  exact h.trans ((big_sum N t ht).trans
    ((Nat.mul_le_mul_left 12 (pool_card N t)).trans_eq (by ring)))

end Odd266.Local

/-!
Applications to the exact targets from #392646 and #400372.
The residue progression count is adapted from Tails.lean (#400372).
-/
namespace Odd266.Local
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R1_H1_R1
open OMA.R_oeis_a266191_R1_H1_R1_H1_R1 Odd266.Barrier
open Classical

lemma retain {J S : Finset ℕ} {g : ℕ → ℕ} (hg : Function.Injective g) :
    J.card ≤ (J.filter (fun j => g j ∉ S)).card + S.card := by
  have hcard : (J.filter (fun j => g j ∈ S)).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn g
    · exact fun _ h => (Finset.mem_filter.mp h).2
    · exact hg.injOn
  have h := Finset.card_filter_add_card_filter_not (s := J) (p := fun j => g j ∈ S)
  omega

lemma adjacent (d r : ℕ) (hr : r = 1 ∨ r = 3)
    :
    11^d / 3 ≤ ((Finset.range (16^d)).filter (fun i =>
      (a (i+2)*a (i+3)).divMaxPow 2 < 256^d ∧
      (a (i+2)*a (i+3)).divMaxPow 2 % 4 = r)).card + 416 * mass (11^d) (4*d+1) := by
  let J := Finset.range (11^d / 3)
  let S := visits (11^d) (4*d+1)
  let g := fun j : ℕ => 3*j + (if r = 1 then 1 else 2)
  let A := J.filter (fun j => g j ∉ S)
  let W := A.filter (fun j => g j+1 ∉ S)
  have hg : Function.Injective g := by intro i j h; unfold g at h; omega
  have h₁ : J.card ≤ A.card + S.card := retain hg
  have h₂ : A.card ≤ W.card + S.card :=
    retain (g := fun j => g j + 1) (fun i j h => hg (Nat.add_right_cancel h))
  have hs (i : ℕ) (hi : i < 11^d+2) (h : i ∉ S) : (a (i+2)).divMaxPow 2 < 16^d := by
    by_contra! he
    have he' : 2^(4*d) ≤ c (i+2) := by rw [pow_mul];exact he
    exact h (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,
      Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) he')⟩)
  have hsize : 11^d ≤ 16^d := Nat.pow_le_pow_left (by decide) _
  refine le_trans (b := W.card + 416 * mass (11^d) (4*d+1)) ?_ (Nat.add_le_add_right ?_ _)
  · have bad : S.card ≤ 208 * mass (11^d) (4*d+1) := core_count _ _ (by omega)
    unfold J at h₁
    rw [Finset.card_range] at h₁
    omega
  · apply Finset.card_le_card_of_injOn g
    · intro j hj
      obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hj
      obtain ⟨hj,hc⟩ := Finset.mem_filter.mp ha
      have hj' : j < 11^d/3 := Finset.mem_range.mp hj
      have hgj : g j < 11^d := by unfold g; split <;> omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hgj.trans_le hsize),?_,?_⟩
      · rw [core_mul (positive _) (positive (g j+1))]
        exact (Nat.mul_lt_mul_of_lt_of_lt (hs _ (by omega) hc)
          (hs _ (by omega) hb)).trans_eq (mul_pow 16 16 d).symm
      · rw [residue]
        unfold g
        split_ifs <;> omega
    · exact hg.injOn

lemma gap (d : ℕ) : (d+10)*10^d ≤ 10*11^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [pow_succ,pow_succ]
    nlinarith [Nat.mul_le_mul_right 11 ih, Nat.zero_le (d * 10^d)]

/-- A constant budget suffices for the small-product supply,
with no extra power of the scale d. -/
theorem supply
    (h : ∀ B : ℕ, ∃ d : ℕ, B ≤ d ∧ 2496 * mass (11^d) (4*d+1) ≤ 11^d) :
    let P := fun i : ℕ => (a (i+2) * a (i+3)).divMaxPow 2
    ∀ r : ℕ, r = 1 ∨ r = 3 → ∀ K : ℕ, ∃ d : ℕ,
      K * 10^d < ((Finset.range (16^d)).filter
        (fun i => P i < 256^d ∧ P i % 4 = r)).card := by
  intro P r hr K
  obtain ⟨d,hd,hw⟩ := h (60*K+100)
  have hp := adjacent d r hr
  have hg := (Nat.mul_le_mul_right (10^d) (show 60*K+100 ≤ d+10 by omega)).trans (gap d)
  have hpos : 0 < 10^d := by positivity
  rw [add_mul,mul_assoc] at hg
  refine ⟨d,?_⟩
  unfold P
  omega

/-- For the high-valuation target we need only the binary lengths of
the actual odd entries with at least 2^(d-3) bits. -/
theorem valuation_supply
    (h : ∃ D : ℕ, ∀ d : ℕ, D ≤ d → 192 * mass (11^d) (2^(d-3)) ≤ 10^d) :
    ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
      ((Finset.range (11^d+2)).filter (fun i => 2^d ≤ padicValNat 2 (a (i+2)))).card ≤ 10^d := by
  obtain ⟨D,hD⟩ := h
  refine ⟨D+3,fun d hd => ?_⟩
  have hb := (valuation_count (11^d) (2^(d-3)) (Nat.one_le_pow _ _ (by decide))).trans (hD d (by omega))
  rw [show (8:ℕ)*2^(d-3) = 2^d by
    rw [show (8:ℕ)=2^3 by decide,←pow_add,show 3+(d-3)=d by omega]] at hb
  exact hb

end Odd266.Local

#print axioms Odd266.Local.local_double
#print axioms Odd266.Local.bit_le
#print axioms Odd266.Local.mul_bits
#print axioms Odd266.Local.bit_rep
#print axioms Odd266.Local.bit_growth
#print axioms Odd266.Local.prior_exact
#print axioms Odd266.Local.pool_card
#print axioms Odd266.Local.ordinary
#print axioms Odd266.Local.copy_code
#print axioms Odd266.Local.tiny
#print axioms Odd266.Local.big_drop
#print axioms Odd266.Local.account
#print axioms Odd266.Local.marks
#print axioms Odd266.Local.tall
#print axioms Odd266.Local.big_sum
#print axioms Odd266.Local.core_count
#print axioms Odd266.Local.valuation_count
#print axioms Odd266.Local.retain
#print axioms Odd266.Local.adjacent
#print axioms Odd266.Local.gap
#print axioms Odd266.Local.supply
#print axioms Odd266.Local.valuation_supply
