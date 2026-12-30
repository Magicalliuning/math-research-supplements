import Scale
/-!
# Simultaneous descent obstructions for a growing range of moduli

Liuning Peng (@Magicalliuning), with OpenAI Codex.
Attainment and descent refer to the entire image, counted by value.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1
namespace Suffix303
noncomputable section
open scoped Classical

def seenAP (t q r : ℕ) := (levels t).filter (fun x => x%q=r)
def failAP (t q r : ℕ) := (stuckAt t).filter (fun x => x%q=r)

/-- At most 20a representatives of a given class can use one prefix,
where a is floor(10^h / q). -/
theorem seen_block_cap {n h q r : ℕ} (rq : r < q) (cap : q ≤ 10^h) :
    (seenAP (n+(h+1)) q r).card ≤ (dictionary n).card * (20*(10^h/q)) := by
  let B := 10^(h+1)
  let a := 10^h/q
  have qp : 0 < q := by omega
  have bp : 0 < B := by unfold B;positivity
  have aq : 10^h = q*a+10^h%q := (Nat.div_add_mod _ _).symm
  have ap : 1 ≤ a := (Nat.le_div_iff_mul_le qp).mpr (by simpa using cap)
  have limit : B ≤ 20*a*q := by
    have le := Nat.mul_le_mul_left q ap
    have rem := Nat.mod_lt (10^h) qp
    unfold B
    rw [pow_succ]
    nlinarith
  let f := fun x => (x/B,x%B/q)
  have maps : Set.MapsTo f (↑(seenAP (n+(h+1)) q r))
      (↑(dictionary n ×ˢ Finset.range (20*a))) := by
    intro x hx
    obtain ⟨lev,_⟩ := Finset.mem_filter.mp hx
    obtain ⟨lt,occ⟩ := Finset.mem_filter.mp lev
    change (x/B,x%B/q) ∈ dictionary n ×ˢ Finset.range (20*a)
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
      x,h+1,occ,rfl⟩,Finset.mem_range.mpr ?_⟩
    · rw [Nat.div_lt_iff_lt_mul bp]
      exact (Finset.mem_range.mp lt).trans_eq (pow_add 10 n (h+1))
    · exact (Nat.div_lt_iff_lt_mul qp).mpr ((Nat.mod_lt x bp).trans_le limit)
  have inj : Set.InjOn f (↑(seenAP (n+(h+1)) q r)) := by
    intro x hx y hy eq
    have e : x/B = y/B := congrArg Prod.fst eq
    have g : x%B/q = y%B/q := congrArg Prod.snd eq
    have m : x ≡ y [MOD q] :=
      (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    have mt : x%B ≡ y%B [MOD q] := by
      apply Nat.ModEq.add_left_cancel' (B*(x/B))
      rw [Nat.div_add_mod,e,Nat.div_add_mod]
      exact m
    have z : x%B = y%B := by
      have u := Nat.div_add_mod (x%B) q
      rw [g,show (x%B)%q=(y%B)%q from mt,Nat.div_add_mod] at u
      exact u.symm
    have u := Nat.div_add_mod x B
    rw [e,z,Nat.div_add_mod] at u
    exact u.symm
  simpa only [Finset.card_product, Finset.card_range,a] using
    Finset.card_le_card_of_injOn f maps inj

/-- The same complete root contributes at least 8a different *attained*
failures to each class. The residue is adjusted inside the appended block. -/
theorem fail_block_floor {n h q r : ℕ} (rq : r < q) :
    (roots n (h+1)).card * (8*(10^h/q)) ≤ (failAP (n+(h+1)) q r).card := by
  let L := 10^h
  let B := 10^(h+1)
  let a := L/q
  let base := fun x : ℕ => B*x+L
  let off := fun x : ℕ => (q+r-base x%q)%q
  let w := fun x i => L+off x+q*i
  let f := fun t : ℕ × ℕ => B*t.1+w t.1 t.2
  let X := roots n (h+1) ×ˢ Finset.range (8*a)
  have qp : 0 < q := by omega
  have bp : 0 < B := by unfold B;positivity
  have legal (x i : ℕ) (hi : i < 8*a) : L ≤ w x i ∧ w x i < B := by
    have p := Nat.mul_le_mul_left q (show i+1 ≤ 8*a from hi)
    have u : a*q ≤ L := Nat.div_mul_le_self _ _
    have t : off x < q := Nat.mod_lt _ qp
    have lp : 0 < L := by unfold L;positivity
    have b : B = L*10 := pow_succ _ _
    unfold w
    constructor
    · omega
    · nlinarith
  have maps : Set.MapsTo f (↑X) (↑(failAP (n+(h+1)) q r)) := by
    rintro ⟨x,i⟩ hx
    obtain ⟨root,hj⟩ := Finset.mem_product.mp hx
    obtain ⟨l,u⟩ := legal x i (Finset.mem_range.mp hj)
    refine Finset.mem_filter.mpr ⟨full_interval root _ l u,?_⟩
    let c := q+r-base x%q
    have m₁ : base x ≡ base x%q [MOD q] := (Nat.mod_mod _ _).symm
    have m₂ : off x ≡ c [MOD q] := Nat.mod_mod _ _
    have e := m₁.add m₂
    have lt := Nat.mod_lt (base x) qp
    rw [show base x%q+c=r+q by unfold c;omega] at e
    change (base x+off x)%q=(r+q)%q at e
    change (B*x+w x i)%q = r
    rw [show B*x+w x i = base x+off x+q*i by unfold w base;omega,
      Nat.add_mul_mod_self_left,e,Nat.add_mod_right,Nat.mod_eq_of_lt rq]
  have read (x i : ℕ) (hi : i < 8*a) : f (x,i)/B = x := by
    change (B*x+w x i)/B = x
    rw [add_comm,Nat.add_mul_div_left _ _ bp,Nat.div_eq_of_lt (legal x i hi).2,zero_add]
  have inj : Set.InjOn f (↑X) := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy eq
    have e := congrArg (fun z => z/B) eq
    change f (x,i)/B=f (y,j)/B at e
    rw [read _ _ (Finset.mem_range.mp (Finset.mem_product.mp hx).2),
        read _ _ (Finset.mem_range.mp (Finset.mem_product.mp hy).2)] at e
    subst y
    change B*x+w x i=B*x+w x j at eq
    have t : q*i=q*j := Nat.add_left_cancel (Nat.add_left_cancel eq)
    have ij := Nat.eq_of_mul_eq_mul_left qp t
    rw [ij]
  simpa only [X,Finset.card_product,Finset.card_range,a,L] using Finset.card_le_card_of_injOn f maps inj

theorem uniform_charge {n h q r k : ℕ} (rq : r < q) (cap : q ≤ 10^h)
    (lots : ¬ Few k (h+1) n) :
    (seenAP (n+(h+1)) q r).card <
      10*tolerance k*(failAP (n+(h+1)) q r).card := by
  have p : 0 < 10^h/q := Nat.div_pos cap (by omega)
  have lower := fail_block_floor (n:=n) (h:=h) rq
  have u : (dictionary n).card < 4*tolerance k*(roots n (h+1)).card := lt_of_not_ge lots
  calc
    _ ≤ _ := seen_block_cap (n:=n) rq cap
    _ < (4*tolerance k*(roots n (h+1)).card)*(20*(10^h/q)) :=
      Nat.mul_lt_mul_of_pos_right u (by positivity)
    _ = 10*tolerance k*((roots n (h+1)).card * (8*(10^h/q))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ lower

/-- A full fraction of the test interval is available. -/
theorem large_layer {m : ℕ} (hm : 0 < m) (miss : ∀ i, 1 ≤ i → a i ≠ m)
    {h : ℕ} (large : 4*rate (guardWidth m)+2 ≤ h) :
    ∃ n, 10^h ≤ n ∧ n < scale h ∧ ¬ Few (guardWidth m) (h+1) n := by
  let k := guardWidth m
  let j := Nat.log 2 (scale h)
  let U := (h+2)^2 * 10^h
  have up : lowCount k (h+1) (2^j) ≤ rate k * U := by
    unfold U
    rw [←mul_assoc]
    exact all_scales hm miss h
  have lower : 4*lowCount k (h+1) (2^j) < scale h := by
    have big : 4*rate k < h+2 := by unfold k;omega
    have u := Nat.mul_lt_mul_of_pos_right big (by unfold U;positivity : 0 < U)
    calc
      _ ≤ 4*(rate k*U) := Nat.mul_le_mul_left _ up
      _ = 4*rate k*U := by ring
      _ < (h+2)*U := u
      _ = scale h := by unfold scale U;ring
  have v : 4*10^h < scale h := by
    apply Nat.mul_lt_mul_of_pos_right _ (by positivity : 0 < 10^h)
    exact lt_of_lt_of_le (by decide : 4 < (2:ℕ)^3) (Nat.pow_le_pow_left (by omega) 3)
  have wide : scale h < 2*2^j := by
    have t := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (scale h)
    rw [pow_succ'] at t
    exact t
  have le : 2^j ≤ scale h := Nat.pow_log_le_self 2 (by unfold scale;positivity)
  by_contra! no
  have sub : Finset.Ico (10^h) (2^j) ⊆ (Finset.range (2^j)).filter (Few k (h+1)) := by
    intro n hn
    obtain ⟨l,u⟩ := Finset.mem_Ico.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr u,no n l (u.trans_le le)⟩
  have c := Finset.card_le_card sub
  rw [Nat.card_Ico] at c
  change 2^j-10^h ≤ lowCount k (h+1) (2^j) at c
  omega

theorem simultaneous_fraction {m : ℕ} (hm : 0 < m) (miss : ∀ i, 1 ≤ i → a i ≠ m)
    (M : ℕ) :
    ∃ t ≥ M, ∀ q r : ℕ, r < q → q*(Nat.log 10 t+3)^3 ≤ t →
      (seenAP t q r).card < 10*tolerance (guardWidth m)*(failAP t q r).card := by
  let h := 4*rate (guardWidth m)+M+2
  obtain ⟨n,lo,hi,lots⟩ := large_layer hm miss (h:=h) (by unfold h;omega)
  let t := n+(h+1)
  have hp : h < 10^h := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) _)
  have hM : M ≤ h := by unfold h;omega
  refine ⟨t,by unfold t;omega,?_⟩
  intro q r rq bound
  have log : h ≤ Nat.log 10 t := Nat.le_log_of_pow_le (by decide) (lo.trans (Nat.le_add_right _ _))
  have cap : q ≤ 10^h := by
    by_contra! gt
    have u := (Nat.mul_lt_mul_of_pos_right gt
      (by positivity : 0 < (Nat.log 10 t+3)^3)).trans_le bound
    have step : (h+2)^3+1 ≤ (Nat.log 10 t+3)^3 := by
      apply Nat.succ_le_of_lt
      exact Nat.pow_lt_pow_left (by omega) (by decide)
    have e := Nat.mul_le_mul_left (10^h) step
    rw [mul_add,mul_one,mul_comm (10^h) ((h+2)^3)] at e
    unfold scale at hi
    unfold t at u e
    omega
  exact uniform_charge rq cap lots
end
end Suffix303
#print axioms Suffix303.simultaneous_fraction

namespace Suffix303
/-- The modulus and the residue may depend on the requested precision
and on t itself. No one fixed progression needs to be tracked. -/
theorem moving_equivalence : H2 ↔
    ∀ C : ℕ, 0 < C → ∃ N, ∀ t ≥ N,
      ∃ q r : ℕ, r < q ∧ q*(Nat.log 10 t+3)^3 ≤ t ∧
        C*(failAP t q r).card ≤ (seenAP t q r).card := by
  constructor
  · intro full C _
    have lim := tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1:ℝ) < 10)
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (lim.eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/64)))
    refine ⟨10^(N+1),?_⟩
    intro t ht
    let j := Nat.log 10 t
    have jpos : N+1 ≤ j := Nat.le_log_of_pow_le (by decide) ht
    have small : (j:ℝ)^3/(10:ℝ)^j < 1/64 := hN _ (by omega)
    rw [div_lt_div_iff₀ (by positivity) (by norm_num),one_mul] at small
    have p : j^3*64 < (10:ℕ)^j := by exact_mod_cast small
    have limj : (j+3)^3 ≤ t := by
      have le := Nat.pow_le_pow_left (show j+3 ≤ 4*j by omega) 3
      rw [mul_pow] at le
      have e : 10^j ≤ t := Nat.pow_log_le_self 10 (by
        have : 0 < (10:ℕ)^(N+1) := by positivity
        omega)
      nlinarith
    refine ⟨1,0,by decide,by rw [one_mul];exact limj,?_⟩
    have empty : failAP t 1 0 = ∅ := by
      classical
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨_,d,lo,_,nz,bad⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hx).1
      have r := Nat.mod_lt x (show 0 < 10^d by positivity)
      obtain ⟨_|i,hi,e⟩ := full _ nz
      · omega
      exact bad _ (r.trans_le lo) (Nat.mod_eq_of_lt r) (.inr ⟨i,e⟩)
    simp [empty]
  · intro test
    by_contra h
    unfold H2 at h
    push Not at h
    obtain ⟨m,hm,miss⟩ := h
    let C := 10*tolerance (guardWidth m)+1
    obtain ⟨N,hN⟩ := test C (by unfold C;omega)
    obtain ⟨t,ht,hard⟩ := simultaneous_fraction hm miss N
    obtain ⟨q,r,rq,cap,low⟩ := hN t ht
    have e := hard q r rq cap
    unfold C at low
    rw [add_mul,one_mul] at low
    omega
end Suffix303
#print axioms Suffix303.moving_equivalence
