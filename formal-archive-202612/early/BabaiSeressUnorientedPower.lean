import BabaiSeressBrokenEdges
import BabaiSeressExactMarker

/-! # 四次幂共轭的逐点正反方向 -/

namespace BabaiSeressUnorientedPower

open Equiv Equiv.Perm Finset BabaiSeressBrokenEdges BabaiSeressDiameterTransfer
  BabaiSeressPrimeFreeGenerators BabaiSeressPowerConjugacy
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

abbrev rotation : Perm (Fin 4) := swap 0 1 * swap 1 2

theorem marked_odd {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    (v : Fin 4 ↪ X) (room : 6≤Fintype.card X) :
    ∃ g : alternatingGroup X, Short S (Fintype.card X^5) g ∧ Odd (orderOf g) ∧
      ∀ i, g.val (v i)=v (rotation i) := by
  have ord : orderOf rotation=3 := orderOf_eq_prime (by decide : rotation^3=1) (by decide : rotation≠1)
  obtain ⟨g,cost,free,_,e,ep,pin⟩ := short_prime_free_pins gen 2 3 (by decide)
    (by decide) (by decide) v rotation ord room
  have odd : Odd (orderOf g) := Nat.not_even_iff_odd.mp (fun h => free (even_iff_two_dvd.mp h))
  have period : rotation^e=rotation^(e%3) := by rw [← ord,pow_mod_orderOf]
  rw [period] at pin
  rcases (show e%3=1 ∨ e%3=2 by omega) with r|r
  · exact ⟨g,cost,odd,by simpa only [r,pow_one] using pin⟩
  · have inv : rotation^2=rotation⁻¹ := by decide
    refine ⟨g⁻¹,short_inv cost,by simpa using odd,fun i => g.val.injective ?_⟩
    change g.val (g.val.symm (v i))=_
    rw [apply_symm_apply]
    have h := pin (rotation i)
    rw [r,inv] at h
    change g.val (v (rotation i))=v (rotation.symm (rotation i)) at h
    simpa only [symm_apply_apply] using h.symm

/-- `p` takes a point moved by `a` to a point fixed by `a`. -/
def Crossing (a p : Perm X) : Prop := ∃ x, a x≠x ∧ a (p x)=p x

omit [Fintype X] [DecidableEq X] in
theorem Crossing.noncommuting {a p : Perm X} (cross : Crossing a p) : ¬Commute a p := by
  rintro eq
  obtain ⟨x,moved,fixed⟩ := cross
  have same := congrArg (fun t : Perm X => t x) eq.eq
  exact moved (p.injective (same.symm.trans fixed))

/-- If the two supports have the same size, a crossing costs at least three
broken edges, including one at a point fixed by `p` and moved by `a`. -/
theorem Crossing.three_le {a p : Perm X} (cross : Crossing a p)
    (same : a.support.card=p.support.card) : 3≤(breaks a p).card := by
  obtain ⟨x,moved,fixed⟩ := cross
  let y := p x
  have xy : x≠y := fun e => moved (by simpa only [← e] using (show a y=y from fixed))
  have fy : a y=y := fixed
  have my : p y≠y := fun e => xy (p.injective (show p x=p y from e.symm))
  have missing : ¬ a.support ⊆ p.support := by
    intro sub
    have eq := eq_of_subset_of_card_le sub same.ge
    have hit : y∈a.support := by rw [eq]; exact mem_support.mpr my
    exact mem_support.mp hit fy
  obtain ⟨z,zm,zf⟩ := Set.not_subset.mp missing
  have az := mem_support.mp zm
  have pz := notMem_support.mp zf
  have xz : x≠z := by rintro rfl; exact xy pz.symm
  have yz : y≠z := by rintro rfl; exact my pz
  have edgeX : x ∈ breaks a p := by
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro e
      exact moved (a.injective ((congrArg a e.symm).trans (fixed.trans e)))
    · intro e
      exact xy ((a.apply_symm_apply x).symm.trans ((congrArg a e.symm).trans fixed))
  have edgeY : y ∈ breaks a p := by
    have inv : a.symm y=y := a.injective (by rw [apply_symm_apply,fy])
    exact mem_filter.mpr ⟨mem_univ _,by rw [fy]; exact my,by rw [inv]; exact my⟩
  have edgeZ : z ∈ breaks a p := by
    refine mem_filter.mpr ⟨mem_univ _,by rw [pz]; exact az.symm,?_⟩
    intro e
    exact az (by simpa only [pz,apply_symm_apply] using congrArg a e)
  have sub : ({x,y,z} : Finset X) ⊆ breaks a p := by
    simpa only [insert_subset_iff,singleton_subset_iff] using And.intro edgeX (And.intro edgeY edgeZ)
  simpa [xy,xz,yz] using card_le_card sub

omit [Fintype X] [DecidableEq X] in
private theorem odd_has_no_two (p : Perm X) (odd : Odd (orderOf p)) (x : X)
    (twice : p (p x)=x) : p x=x := by
  obtain ⟨k,hk⟩ := odd
  have stay (j : ℕ) : ((p^2)^j) x=x := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ',mul_apply,ih]
      exact twice
  have ret := congrArg (fun a : Perm X => a x) (pow_orderOf_eq_one p)
  rw [hk,pow_succ',pow_mul] at ret
  simpa only [mul_apply,stay,one_apply] using ret

/-- The same short odd-order word admits a conjugator of length at most `n²`
with a forced crossing, and another with the crossing and at most three broken
edges. Each existential has its own conjugator. -/
theorem two_conjugators {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    (v : Fin 4 ↪ X) (room : 6≤Fintype.card X) :
    ∃ g : alternatingGroup X, Short S (Fintype.card X^5) g ∧ Odd (orderOf g) ∧
      (∃ h : alternatingGroup X, Short S (Fintype.card X^2) h ∧
        Crossing (g^4).val (h*g*h⁻¹).val) ∧
      (∃ h : alternatingGroup X, Crossing (g^4).val (h*g*h⁻¹).val ∧
        (breaks (g^4).val (h*g*h⁻¹).val).card=3) := by
  obtain ⟨g,cost,odd,pin⟩ := marked_odd gen v room
  have powers (j : ℕ) (i : Fin 4) : (g^j).val (v i)=v ((rotation^j) i) := by
    induction j generalizing i with
    | zero => rfl
    | succ j ih => simpa only [pow_succ,Subgroup.coe_mul,mul_apply,pin] using ih (rotation i)
  have moved : g.val (v 0)=v 1 := pin 0
  have moved4 : (g^4).val (v 0)=v 1 := powers 4 0
  have fixed4 : (g^4).val (v 3)=v 3 := powers 4 3
  have ne (i j : Fin 4) (dif : i≠j) : v i≠v j := fun h => dif (v.injective h)
  let t₀ := swap (v 1) (v 3) * swap (v 3) (v 2)
  have cyc : t₀.IsThreeCycle := by
    dsimp only [t₀]
    rw [swap_comm (v 1) (v 3)]
    exact isThreeCycle_swap_mul_swap_same (ne 3 1 (by decide)) (ne 3 2 (by decide)) (ne 1 2 (by decide))
  let t : alternatingGroup X := ⟨t₀,cyc.mem_alternatingGroup⟩
  have tf : t.val (v 0)=v 0 := by
    simp only [t,t₀,mul_apply,swap_apply_of_ne_of_ne (ne 0 3 (by decide)) (ne 0 2 (by decide)),
      swap_apply_of_ne_of_ne (ne 0 1 (by decide)) (ne 0 3 (by decide))]
  have tm : t.val (v 1)=v 3 := by
    simp only [t,t₀,mul_apply,swap_apply_of_ne_of_ne (ne 1 3 (by decide)) (ne 1 2 (by decide)),
      swap_apply_left]
  have cross {p : Perm X} (hit : p (v 0)=v 3) : Crossing (g^4).val p :=
    ⟨v 0,by rw [moved4]; exact ne 1 0 (by decide),by rw [hit,fixed4]⟩
  refine ⟨g,cost,odd,?_,?_⟩
  · obtain ⟨h,hc,eq⟩ := short_transporter gen (v 0,v 1) t
    have hf : h.val (v 0)=v 0 := (congrArg Prod.fst eq).trans tf
    have hm : h.val (v 1)=v 3 := (congrArg Prod.snd eq).trans tm
    have hi : h.val.symm (v 0)=v 0 := h.val.injective (by rw [apply_symm_apply,hf])
    exact ⟨h,by simpa [sq] using hc,cross (by
      change h.val (g.val (h.val.symm (v 0)))=v 3
      rw [hi,moved,hm])⟩
  · obtain ⟨j,jc⟩ := even_power_conjugator g 2 (by simpa only [Subgroup.orderOf_coe] using odd.coprime_two_left)
    have rel : (t*j)*g*(t*j)⁻¹=t*g^4*t⁻¹ := by
      rw [show (t*j)*g*(t*j)⁻¹=t*(j*g*j⁻¹)*t⁻¹ by group,jc]
    refine ⟨t*j,?_,?_⟩
    · rw [rel]
      have ti : t.val.symm (v 0)=v 0 := t.val.injective (by rw [apply_symm_apply,tf])
      apply cross
      change t.val ((g^4).val (t.val.symm (v 0)))=v 3
      rw [ti,moved4,tm]
    · rw [rel]
      let a := (g^4).val
      let p := (t*g^4*t⁻¹).val
      have stable {x : X} (h₁ : x≠v 1) (h₂ : x≠v 2) (h₃ : x≠v 3) : t.val x=x := by
        change (swap (v 1) (v 3)) (swap (v 3) (v 2) x)=x
        rw [swap_apply_of_ne_of_ne h₃ h₂,swap_apply_of_ne_of_ne h₁ h₃]
      have a₁ : a (v 1)=v 2 := powers 4 1
      have a₂ : a (v 2)=v 0 := powers 4 2
      have t₂ : t.val (v 2)=v 1 := by simp [t,t₀,mul_apply]
      have inc : breaks a p ⊆ {v 0,v 2,v 3} := by
        intro x hx
        by_contra outside
        have h₀ : x≠v 0 := fun e => outside (by simp [e])
        have h₂ : x≠v 2 := fun e => outside (by simp [e])
        have h₃ : x≠v 3 := fun e => outside (by simp [e])
        obtain ⟨fwd,rev⟩ := (mem_filter.mp hx).2
        by_cases h₁ : x=v 1
        · subst x
          apply rev
          change t.val (a (t.val.symm (v 1)))=a.symm (v 1)
          have ti : t.val.symm (v 1)=v 2 := t.val.injective (by rw [apply_symm_apply,t₂])
          rw [ti,a₂,tf]
          exact a.injective (by rw [apply_symm_apply]; exact moved4)
        · have ti : t.val.symm x=x := t.val.injective (by rw [apply_symm_apply,stable h₁ h₂ h₃])
          apply fwd
          change t.val (a (t.val.symm x))=a x
          rw [ti]
          exact stable (fun e => h₀ (a.injective (e.trans moved4.symm)))
            (fun e => h₁ (a.injective (e.trans a₁.symm)))
            (fun e => h₃ (a.injective (e.trans fixed4.symm)))
      have cap : (breaks a p).card≤3 :=
        (card_le_card inc).trans (by grw [card_insert_le,card_insert_le,card_singleton])
      have tInv : t.val.symm (v 0)=v 0 := t.val.injective (by rw [apply_symm_apply,tf])
      have crossing : Crossing a p := cross (by change t.val (a (t.val.symm (v 0)))=v 3; rw [tInv]; exact (congrArg t.val moved4).trans tm)
      exact Nat.le_antisymm cap (crossing.three_le (card_support_conj (σ := t.val) (τ := a)).symm)

/-- Word lengths are measured before taking conjugates or commutators. -/
theorem seed_of_crossing {S : Set (alternatingGroup X)} {g h : alternatingGroup X}
    {L H : ℕ} (gc : Short S L g) (hc : Short S H h) (odd : Odd (orderOf g))
    (cross : Crossing (g^4).val (h*g*h⁻¹).val) :
    ∃ w : alternatingGroup X, w≠1 ∧ Short S (10*L+4*H) w ∧
      w.val.support.card≤2*(breaks (g^4).val (h*g*h⁻¹).val).card := by
  let a := g^4
  let p := h*g*h⁻¹
  let w := (a*p)⁻¹*(p*a)
  have ne : w≠1 := fun e => cross.noncommuting (congrArg Subtype.val (inv_mul_eq_one.mp e))
  have semi : SemiconjBy h g p := by change h*g=(h*g*h⁻¹)*h; group
  have po : Odd (orderOf p.val) := by rw [Subgroup.orderOf_coe,← semi.orderOf_eq h]; exact odd
  have ac := short_mul (short_mul gc gc) (short_mul gc gc)
  rw [← sq,← sq,← pow_mul] at ac
  have pc := short_mul (short_mul hc gc) (short_inv hc)
  have wc := short_mul (short_inv (short_mul ac pc)) (short_mul pc ac)
  exact ⟨w,ne,short_mono (by omega) wc,commutation_defects a.val p.val (odd_has_no_two p.val po)⟩

/-- The unoriented agreement need only hold outside an eighth of the points.
The hypothesis asks for one conjugator with both properties. -/
theorem conjecture_iff_unoriented_power :
    (type_of% @BabaiSeressConjectures.babai_seress_conjecture_alternating) ↔
    ∃ D : ℕ, ∀ n : ℕ, 400≤n → ∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S=⊤ →
      ∃ g h : alternatingGroup (Fin n), Short S (n^5) g ∧ Odd (orderOf g) ∧
        Short S (n^D) h ∧ Crossing (g^4).val (h*g*h⁻¹).val ∧
        8*(breaks (g^4).val (h*g*h⁻¹).val).card≤n := by
  constructor
  · rintro ⟨D,diam⟩
    refine ⟨D,fun n hn S gen => ?_⟩
    obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin 4)≤Fintype.card (Fin n) by simp; omega)
    obtain ⟨g,gc,odd,_,h,cross,cap⟩ := two_conjugators gen v (by simp; omega)
    exact ⟨g,h,by simpa using gc,odd,
      BabaiSeressOrderWindow.short_of_global_diameter gen (by exact_mod_cast diam n) h,cross,by omega⟩
  · rintro ⟨D,get⟩
    let E := max 5 D
    apply BabaiSeressQuarterSupport.conjecture_iff_quarter_support.mpr
    refine ⟨E+1,fun n hn S gen => ?_⟩
    obtain ⟨g,h,gc,odd,hc,cross,cap⟩ := get n hn S gen
    have gs := short_mono (Nat.pow_le_pow_right (by omega : 0<n) (le_max_left 5 D)) gc
    have hs := short_mono (Nat.pow_le_pow_right (by omega : 0<n) (le_max_right 5 D)) hc
    obtain ⟨w,ne,cost,sparse⟩ := seed_of_crossing gs hs odd cross
    refine ⟨w,ne,short_mono ?_ cost,by omega⟩
    change 10*n^E+4*n^E≤n^(E+1)
    rw [pow_succ']
    nlinarith only [Nat.mul_le_mul_right (n^E) (show 14≤n by omega)]

end BabaiSeressUnorientedPower

#print axioms BabaiSeressUnorientedPower.two_conjugators
#print axioms BabaiSeressUnorientedPower.Crossing.three_le
#print axioms BabaiSeressUnorientedPower.conjecture_iff_unoriented_power
