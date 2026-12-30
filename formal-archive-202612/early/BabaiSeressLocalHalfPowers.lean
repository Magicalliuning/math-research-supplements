import BabaiSeressBoundedOrbitLaws

/-! # A half power in the action on selected odd blocks -/

namespace BabaiSeressLocalHalfPowers

open Equiv Equiv.Perm Finset BabaiSeressMarkedKernels BabaiSeressPureProduct
  BabaiSeressBoundedOrbitLaws BabaiSeressDiameterTransfer
open scoped Classical

private theorem fixed_on_odd {b : ℕ} (odd : Odd b) (p : Perm (Fin b)) (sq : p*p=1) :
    ∃ t, p t=t := by
  by_contra! all
  have full : p.support=univ := Finset.eq_univ_of_forall (fun t => mem_support.mpr (all t))
  have dv := two_dvd_card_support (show p^2=1 by rwa [pow_two])
  rw [full,card_univ,Fintype.card_fin] at dv
  obtain ⟨j,hj⟩ := odd
  omega

/-- Only the recorded block permutations enter the period bound. Outside the
blocks the given word may act with arbitrarily large order. -/
theorem pure_of_odd_blocks {m r b F D K E : ℕ} (degree : 3 ≤ m)
    {T : Set (Mark × A m)} (gen : Subgroup.closure T=⊤) {w : Mark × A m}
    (wc : Short T (m^D) w) (even : 2 ∣ orderOf w.1)
    (chart : Fin r × Fin b ↪ Fin m) (model : Fin r → Perm (Fin b))
    (tracks : ∀ i t, w.2.val (chart (i,t))=chart (i,model i t))
    (odd : Odd b) (cover : 3*m ≤ 4*(r*b)) (density : m ≤ F*r) (fp : 0 < F)
    (positive : 0 < E) (budget : E ≤ m^K) (markPeriod : w.1^E=1)
    (localPeriod : ∀ i, model i^E=1) :
    ∃ a : Mark, a≠1 ∧ Short T (2*m^(D+K+1+262144*F+400)+1) (a,(1 : A m)) := by
  classical
  let g : Mark × (Fin r → Perm (Fin b)) := (w.1,model)
  let M := orderOf g
  have both (j : ℕ) : g^j=(w.1^j,fun i => model i^j) := by
    apply Prod.ext
    · rfl
    · funext i
      exact Pi.pow_apply _ _ _
  have period : g^E=1 := Prod.ext (by rw [both,markPeriod]; rfl)
    (by rw [both]; exact funext localPeriod)
  have cap : M ≤ E := Nat.le_of_dvd positive (orderOf_dvd_of_pow_eq_one period)
  have evenM : 2 ∣ M := even.trans (orderOf_dvd_of_pow_eq_one (by
    have h := congrArg Prod.fst (pow_orderOf_eq_one g)
    rw [both] at h
    exact h))
  let e := M/2
  have twice : e*2=M := Nat.div_mul_cancel evenM
  have half : g^e≠1 := by
    intro eq
    have le := orderOf_le_of_pow_eq_one (show 0 < e from Nat.div_pos
      (Nat.le_of_dvd (orderOf_pos g) evenM) (by decide)) eq
    change M ≤ e at le
    have pos : 0 < M := orderOf_pos g
    omega
  have modelSquare (i : Fin r) : model i^e*model i^e=1 := by
    have sq : g^(e*2)=1 := by rw [twice]; exact pow_orderOf_eq_one g
    rw [both] at sq
    simpa only [pow_mul,pow_two] using congrFun (congrArg Prod.snd sq) i
  have transport (k : ℕ) (i : Fin r) (t : Fin b) :
      (w^k).2.val (chart (i,t))=chart (i, (model i^k) t) := by
    induction k generalizing t with
    | zero => simp
    | succ k ih =>
      simp only [pow_succ,Prod.snd_mul,Subgroup.coe_mul,mul_apply,tracks,ih]
  let z := w^e
  have zn : z≠1 := by
    intro id
    apply half
    rw [both]
    apply Prod.ext
    · exact congrArg Prod.fst id
    · funext i
      apply Equiv.ext
      intro t
      have eq := transport e i t
      change z.2.val _=_ at eq
      rw [id] at eq
      exact (congrArg Prod.snd (chart.injective eq)).symm
  have powCost (j : ℕ) : Short T (m^D*j) (w^j) := by
    induction j with
    | zero => intro x; simp
    | succ j ih => simpa [pow_succ,Nat.mul_succ] using short_mul ih wc
  have zc : Short T (m^(D+K)) z := by
    rw [pow_add]
    exact short_mono (Nat.mul_le_mul_left _ ((Nat.div_le_self M 2).trans (cap.trans budget))) (powCost e)
  choose point pointFixed using fun i => fixed_on_odd odd (model i^e) (modelSquare i)
  let fixedChart : Fin r ↪ Fin m :=
    ⟨fun i => chart (i,point i),fun _ _ h => congrArg Prod.fst (chart.injective h)⟩
  let blocks := univ.map chart
  let fixes := univ.map fixedChart
  have sb : (z.2*z.2).val.support ⊆ blocksᶜ := by
    intro x hx
    apply mem_compl.mpr
    intro h
    obtain ⟨⟨i,t⟩,_,rfl⟩ := mem_map.mp h
    apply mem_support.mp hx
    change (w^e).2.val ((w^e).2.val (chart (i,t)))=_
    rw [transport,transport]
    exact congrArg (fun y => chart (i,y)) (Equiv.congr_fun (modelSquare i) t)
  have sf : z.2.val.support ⊆ fixesᶜ := by
    intro x hx
    apply mem_compl.mpr
    intro h
    obtain ⟨i,_,rfl⟩ := mem_map.mp h
    apply mem_support.mp hx
    change (w^e).2.val (chart (i,point i))=chart (i,point i)
    rw [transport,pointFixed]
  have nb := card_compl_add_card blocks
  have nf := card_compl_add_card fixes
  have sb' := card_le_card sb
  have sf' := card_le_card sf
  simp only [blocks,fixes,card_map,card_univ,Fintype.card_prod,Fintype.card_fin] at nb nf sb' sf'
  apply pure_of_sparse_square degree fp gen zn zc (by omega)
  calc
    _ ≤ F*(univ.map fixedChart)ᶜ.card+F*r := Nat.add_le_add (Nat.mul_le_mul_left _ sf') density
    _ = F*m := by rw [← Nat.mul_add,nf]

/-- All degree-`b` block permutations have a common period dividing `b!`.
No relation between their actions on distinct blocks is required. -/
theorem pure_of_bounded_odd_blocks {m r b F D K : ℕ} (degree : 3 ≤ m)
    {T : Set (Mark × A m)} (gen : Subgroup.closure T=⊤) {w : Mark × A m}
    (wc : Short T (m^D) w) (even : 2 ∣ orderOf w.1)
    (chart : Fin r × Fin b ↪ Fin m) (model : Fin r → Perm (Fin b))
    (tracks : ∀ i t, w.2.val (chart (i,t))=chart (i,model i t))
    (odd : Odd b) (cover : 3*m ≤ 4*(r*b)) (density : m ≤ F*r) (fp : 0 < F)
    (budget : 60*b.factorial ≤ m^K) :
    ∃ a : Mark, a≠1 ∧ Short T (2*m^(D+K+1+262144*F+400)+1) (a,(1 : A m)) := by
  have card : Nat.card Mark=60 := by
    rw [Nat.card_eq_fintype_card,card_alternatingGroup,Fintype.card_fin]; decide
  have q : Nat.card (Perm (Fin b))=b.factorial := by rw [Nat.card_perm,Nat.card_fin]
  apply pure_of_odd_blocks degree gen wc even chart model tracks odd cover density fp
    (Nat.mul_pos (by decide) b.factorial_pos) budget
  · rw [← card,pow_mul,pow_natCard_eq_one,one_pow]
  · intro i
    rw [Nat.mul_comm,← q,pow_mul,pow_natCard_eq_one,one_pow]

end BabaiSeressLocalHalfPowers
