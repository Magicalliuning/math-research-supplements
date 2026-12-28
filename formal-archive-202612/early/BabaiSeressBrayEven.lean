import BabaiSeressInvolutionGenerators
import BabaiSeressMatchingAverage

/-!
# 有指定不动点的短中心化子元素

把 `t` 的两条边接成交替四圈，并令共轭元在一个预留集合上与 `t` 相容。
若 `t tʰ` 的短幂都只有很少的不动点，则其阶至多为 `n`，取半阶幂
得到一个与 `t` 交换的短对合。半阶幂固定整个预留集合。
-/

namespace BabaiSeressBrayEven

open Equiv Equiv.Perm Finset Function BabaiSeressDiameterTransfer
  BabaiSeressRegularPeriods BabaiSeressTwoInvolutions BabaiSeressMatchingAverage

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
private theorem double_period {g : Perm X} {a b : X} (ab : a≠b) (ga : g a=b) (gb : g b=a) :
    2 ∣ orderOf g := by
  let r := minimalPeriod (g : X → X) a
  have test (j : ℕ) : r ∣ j ↔ (g^j) a=a := by
    rw [← isPeriodicPt_iff_minimalPeriod_dvd,Equiv.Perm.coe_pow]; rfl
  have dv := (test 2).mpr (by simp [sq,mul_apply,ga,gb])
  have one : r≠1 := by
    intro hr
    have e := (test 1).mp (hr ▸ dvd_refl _)
    exact ab (ga.symm.trans (by simpa using e)).symm
  rw [← ((Nat.dvd_prime Nat.prime_two).mp dv).resolve_left one]
  exact (test _).mpr (by simp)

theorem centralizer_or_many_fixed {S : Set (alternatingGroup X)} {t h : alternatingGroup X}
    {T H F : ℕ} (tc : Short S T t) (hc : Short S H h) (tt : t*t=1)
    (below : F^2 < Fintype.card X) (P : Finset X)
    (prescribed : ∀ x ∈ P, ((t*(h*t*h⁻¹) : alternatingGroup X) : Perm X) x=x)
    (a b : X) (ab : a≠b)
    (ga : ((t*(h*t*h⁻¹) : alternatingGroup X) : Perm X) a=b)
    (gb : ((t*(h*t*h⁻¹) : alternatingGroup X) : Perm X) b=a) :
    let L := (2*T+2*H)*Fintype.card X
    (∃ w : alternatingGroup X, w≠1 ∧ Short S L w ∧
      F < Fintype.card {x : X // (w : Perm X) x=x}) ∨
    (∃ u : alternatingGroup X, u≠1 ∧ u*u=1 ∧ Short S L u ∧ Commute t u ∧
      ∀ x ∈ P, (u : Perm X) x=x) := by
  let z := t*(h*t*h⁻¹)
  let p : Perm X := z
  let n := Fintype.card X
  let K := 2*T+2*H
  change (∃ w : alternatingGroup X, w≠1 ∧ Short S (K*n) w ∧ _) ∨ _
  by_cases good : ∃ w : alternatingGroup X, w≠1 ∧ Short S (K*n) w ∧
      F < Fintype.card {x : X // (w : Perm X) x=x}
  · exact Or.inl good
  right
  push Not at good
  have cost : Short S K z :=
    short_mono (by dsimp [K]; omega) (short_mul tc (short_mul (short_mul hc tc) (short_inv hc)))
  have powers (e : ℕ) : Short S (K*e) (z^e) := by
    induction e with
    | zero => intro x; simp
    | succ e ih => simpa [pow_succ,Nat.mul_succ] using short_mul ih cost
  have ord : orderOf p ≤ n := (regular_periods_of_few_fixed p below (by
    intro e _ small ne
    exact good (z^e) (fun eq => ne (congrArg Subtype.val eq))
      (short_mono (Nat.mul_le_mul_left K small) (powers e)))).1
  let e := orderOf p/2
  let u := z^e
  have exactOrder : orderOf (u : Perm X)=2 :=
    orderOf_pow_orderOf_div (orderOf_pos p).ne' (double_period (g := p) ab ga gb)
  have ne : u≠1 := by intro eq; simp [eq] at exactOrder
  have sq : u*u=1 := by
    apply Subtype.ext
    change (u : Perm X)*(u : Perm X)=1
    rw [← sq, ← exactOrder, pow_orderOf_eq_one]
  have rev : (t : Perm X)*p=p⁻¹*(t : Perm X) := by
    apply congrArg Subtype.val (show t*z=z⁻¹*t from ?_)
    have ti := mul_eq_one_iff_inv_eq.mp tt
    calc
      _ = h*t*h⁻¹ := by dsimp only [z]; rw [← mul_assoc,tt,one_mul]
      _ = h*t⁻¹*h⁻¹ := by rw [ti]
      _ = _ := by dsimp only [z]; group
  have com : Commute t u := by
    apply Subtype.ext
    change (t : Perm X)*p^e=p^e*(t : Perm X)
    have ui : (p^e)⁻¹=p^e := congrArg Subtype.val (mul_eq_one_iff_inv_eq.mp sq)
    rw [reflect_pow rev,ui]
  refine ⟨u,ne,sq,short_mono (Nat.mul_le_mul_left K ((Nat.div_le_self ..).trans ord)) (powers e),com,?_⟩
  intro x hx
  change (p^e) x=x
  have fix : p x=x := prescribed x hx
  have allFixed (j : ℕ) : (p^j) x=x := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ',mul_apply,ih,fix]
  exact allFixed e

/-- Every prescribed set of `k` points can be fixed by the output.  All costs
refer to the original, possibly nonsymmetric, generating set `S`. -/
theorem pin_in_centralizer {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    {t : alternatingGroup X} {T F : ℕ} (tc : Short S T t) (tt : t*t=1)
    (below : F^2 < Fintype.card X) (B : Finset X)
    (enough : 2*B.card+2 < (t : Perm X).support.card)
    (room : 2*B.card+6 ≤ Fintype.card X) :
    let L := (2*T+2*Fintype.card X^(2*B.card+4))*Fintype.card X
    (∃ w : alternatingGroup X, w≠1 ∧ Short S L w ∧
      F < Fintype.card {x : X // (w : Perm X) x=x}) ∨
    (∃ u : alternatingGroup X, u≠1 ∧ u*u=1 ∧ Short S L u ∧ Commute t u ∧
      ∀ x ∈ B, (u : Perm X) x=x) := by
  classical
  let p : Perm X := t
  let P := B ∪ B.map p.toEmbedding
  have back (x : X) : p (p x)=x := congrArg (fun g : alternatingGroup X => (g : Perm X) x) tt
  have closed {x : X} (hx : x ∈ P) : p x ∈ P := by
    rcases mem_union.mp hx with left|right
    · exact mem_union_right _ (mem_map.mpr ⟨x,left,rfl⟩)
    · obtain ⟨y,hy,rfl⟩ := mem_map.mp right
      exact mem_union_left _ (show p (p y) ∈ B by rw [back]; exact hy)
  have pc : P.card ≤ 2*B.card := by simpa [P,two_mul] using card_union_le B (B.map p.toEmbedding)
  change 2*B.card+2 < p.support.card at enough
  obtain ⟨a,ha,hap⟩ := exists_mem_notMem_of_card_lt_card (show P.card < p.support.card by omega)
  let b := p a
  have ab : a≠b := (Perm.mem_support.mp ha).symm
  have bp : b ∉ P := fun h => hap (back a ▸ closed h)
  let Q := insert a (insert b P)
  have qc : Q.card ≤ P.card+2 := by dsimp [Q]; grw [card_insert_le,card_insert_le]
  obtain ⟨c,hc,hcQ⟩ := exists_mem_notMem_of_card_lt_card (show Q.card < p.support.card by omega)
  let d := p c
  have cd : c≠d := (Perm.mem_support.mp hc).symm
  change c ∉ insert a (insert b P) at hcQ
  simp only [mem_insert,not_or] at hcQ
  have ca : c≠a := hcQ.1
  have cb : c≠b := hcQ.2.1
  have da : d≠a := fun eq => cb ((back c).symm.trans (congrArg p eq))
  have db : d≠b := p.injective.ne ca
  let A := insert c (insert d Q)
  have acard : A.card ≤ 2*B.card+4 := by
    have cap : A.card ≤ Q.card+2 := by dsimp [A]; grw [card_insert_le,card_insert_le]
    omega
  let i : A ↪ X := Function.Embedding.subtype (· ∈ A)
  let f := swap b c
  obtain ⟨k,hr⟩ := tuple_transporter (by simp only [Fintype.card_coe]; omega)
    i (i.trans f.toEmbedding)
  obtain ⟨h,hcost,hit⟩ := short_transporter gen i k
  have onA (x : X) (hx : x ∈ A) : (h : Perm X) x=f x :=
    DFunLike.congr_fun (hit.trans hr) (⟨x,hx⟩ : A)
  have ha' : (h : Perm X) a=a := (onA _ (by simp [A,Q])).trans (swap_apply_of_ne_of_ne ab ca.symm)
  have hd' : (h : Perm X) d=d := (onA _ (by simp [A])).trans (swap_apply_of_ne_of_ne db cd.symm)
  have hb' : (h : Perm X) b=c := (onA _ (by simp [A,Q])).trans (swap_apply_left ..)
  have hc' : (h : Perm X) c=b := (onA _ (by simp [A])).trans (swap_apply_right ..)
  have fixed {x : X} (hx : x ∈ P) : (h : Perm X) x=x := by
    apply (onA _ (by simp [A,Q,hx])).trans
    exact swap_apply_of_ne_of_ne (fun e => bp (e ▸ hx)) (fun e => hcQ.2.2 (e ▸ hx))
  have inv {x : X} (hx : (h : Perm X) x=x) : (h : Perm X)⁻¹ x=x :=
    (h : Perm X).injective (((h : Perm X).apply_symm_apply _).trans hx.symm)
  have short : Short S (Fintype.card X^(2*B.card+4)) h := by
    apply short_mono _ hcost
    rw [Fintype.card_embedding_eq,Fintype.card_coe]
    exact (Nat.descFactorial_le_pow ..).trans (Nat.pow_le_pow_right (by omega) acard)
  apply centralizer_or_many_fixed tc short tt below B _ a d da.symm
  · change p ((h : Perm X) (p ((h : Perm X)⁻¹ a)))=d
    rw [inv ha',show p a=b from rfl,hb']
  · change p ((h : Perm X) (p ((h : Perm X)⁻¹ d)))=a
    rw [inv hd',show p d=c from back c,hc',show p b=a from back a]
  · intro x hx
    have inP : x ∈ P := mem_union_left _ hx
    change p ((h : Perm X) (p ((h : Perm X)⁻¹ x)))=x
    rw [inv (fixed inP),fixed (closed inP),back]

/-- A `k`-tuple cover counts distinct permutations even when witnesses repeat. -/
theorem tuple_cover_bound {F k : ℕ} (U : Finset (alternatingGroup X))
    (bound : ∀ u ∈ U, Fintype.card {x : X // (u : Perm X) x=x} ≤ F)
    (get : ∀ v : Fin k → X, ∃ u : U, ∀ j, (u.val : Perm X) (v j)=v j) :
    Fintype.card X^k ≤ U.card*F^k := by
  classical
  choose select fixed using get
  let Fix (u : U) := {x : X // (u.val : Perm X) x=x}
  have emb (u : U) : Nonempty (Fix u ↪ Fin F) := by
    exact Function.Embedding.nonempty_of_card_le (by simpa [Fix] using bound u.val u.2)
  let encode (v : Fin k → X) : U × (Fin k → Fin F) :=
    (select v,fun j => (emb (select v)).some ⟨v j,fixed v j⟩)
  have transport {u₁ u₂ : U} (eq : u₁=u₂) (x : X)
      (h₁ : (u₁.val : Perm X) x=x) (h₂ : (u₂.val : Perm X) x=x) :
      (emb u₁).some ⟨x,h₁⟩=(emb u₂).some ⟨x,h₂⟩ := by subst u₂; rfl
  have inj : Injective encode := by
    intro v w eq
    have left : select v=select w := congrArg Prod.fst eq
    have right := congrArg Prod.snd eq
    funext j
    have h := congrFun right j
    change (emb (select v)).some ⟨v j,fixed v j⟩=(emb (select w)).some ⟨w j,fixed w j⟩ at h
    have fv : ((select w).val : Perm X) (v j)=v j := left ▸ fixed v j
    have translate := transport left (v j) (fixed v j) fv
    exact congrArg Subtype.val ((emb (select w)).some.injective (translate.symm.trans h))
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Fintype.card_coe]
    using Fintype.card_le_of_injective encode inj

/-- The family fixes one common point. Its size counts distinct permutations
in the original action, even when many choices of pins give the same word. -/
theorem many_in_centralizer {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    {t : alternatingGroup X} {T F k : ℕ} (tc : Short S T t) (tt : t*t=1)
    (below : F^2 < Fintype.card X) (x₀ : X)
    (enough : 2*(k+1)+2 < (t : Perm X).support.card)
    (room : 2*(k+1)+6 ≤ Fintype.card X) :
    let L := (2*T+2*Fintype.card X^(2*(k+1)+4))*Fintype.card X
    (∃ w : alternatingGroup X, w≠1 ∧ Short S L w ∧
      F < Fintype.card {x : X // (w : Perm X) x=x}) ∨
    (∃ U : Finset (alternatingGroup X), Fintype.card X^k ≤ U.card*F^k ∧
      ∀ u ∈ U, u≠1 ∧ u*u=1 ∧ Short S L u ∧ Commute t u ∧ (u : Perm X) x₀=x₀) := by
  classical
  let n := Fintype.card X
  let L := (2*T+2*n^(2*(k+1)+4))*n
  by_cases large : ∃ w : alternatingGroup X, w≠1 ∧ Short S L w ∧
      F < Fintype.card {x : X // (w : Perm X) x=x}
  · exact Or.inl large
  right
  push Not at large
  let U := univ.filter (fun u : alternatingGroup X => u≠1 ∧ u*u=1 ∧ Short S L u ∧
    Commute t u ∧ (u : Perm X) x₀=x₀)
  have get (v : Fin k → X) : ∃ u : U, ∀ j, (u.val : Perm X) (v j)=v j := by
    let B := insert x₀ (univ.image v)
    have cap : B.card ≤ k+1 := (card_insert_le ..).trans
      (Nat.add_le_add_right (by simpa using card_image_le (s := (univ : Finset (Fin k))) (f := v)) 1)
    have len : (2*T+2*n^(2*B.card+4))*n ≤ L := by
      dsimp [L]
      gcongr
      omega
    rcases pin_in_centralizer gen tc tt below B (by omega) (by omega) with
      ⟨w,ne,cost,many⟩|⟨u,ne,sq,cost,cent,fix⟩
    · exact (Nat.not_lt_of_ge (large _ ne (short_mono len cost)) many).elim
    · exact ⟨⟨u,mem_filter.mpr ⟨mem_univ _,ne,sq,short_mono len cost,cent,
        fix _ (mem_insert_self ..)⟩⟩,fun j => fix _ (mem_insert_of_mem (mem_image_of_mem v (mem_univ j)))⟩
  refine ⟨U,tuple_cover_bound U ?_ get,fun _ hu => (mem_filter.mp hu).2⟩
  intro u hu
  obtain ⟨ne,_,cost,_,_⟩ := (mem_filter.mp hu).2
  exact large u ne cost

/-- Start with arbitrary generators. The entire centralizing family is in a
single polynomial ball for fixed `k`, and its common fixed point is moved by `t`. -/
theorem many_from_arbitrary_generators {n F k : ℕ} {S : Set (alternatingGroup (Fin n))}
    (gen : Subgroup.closure S=⊤) (hn : 5≤n) (below : F^2<n)
    (enough : 2*(k+1)+2+F<n) (room : 2*(k+1)+6≤n) :
    let L := (2*n^3+2*n^(2*(k+1)+4))*n
    (∃ w : alternatingGroup (Fin n), w≠1 ∧ Short S L w ∧
      F < Fintype.card {x : Fin n // (w : Perm (Fin n)) x=x}) ∨
    (∃ (t : alternatingGroup (Fin n)) (x₀ : Fin n) (U : Finset (alternatingGroup (Fin n))),
      t≠1 ∧ t*t=1 ∧ Short S (n^3) t ∧ (t : Perm (Fin n)) x₀≠x₀ ∧ n^k ≤ U.card*F^k ∧
      ∀ u ∈ U, u≠1 ∧ u*u=1 ∧ Short S L u ∧ Commute t u ∧ (u : Perm (Fin n)) x₀=x₀) := by
  classical
  rcases BabaiSeressInvolutionGenerators.fixed_or_involution_generators hn below S gen with
    ⟨w,ne,cost,many⟩|⟨t,ne,tt,tc,few,_⟩
  · left
    refine ⟨w,ne,short_mono ?_ cost,many⟩
    exact (show n^3 ≤ 2*n^3+2*n^(2*(k+1)+4) by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  let p : Perm (Fin n) := t
  have count := (univ : Finset (Fin n)).card_filter_add_card_filter_not (fun x => p x=x)
  change Fintype.card {x : Fin n // p x=x} ≤ F at few
  rw [Fintype.card_subtype] at few
  have complement : (univ.filter (fun x : Fin n => p x=x)).card+p.support.card=n := by
    simpa [Perm.support] using count
  have hasPair : 2*(k+1)+2 < p.support.card := by omega
  obtain ⟨x₀,hx⟩ := card_pos.mp (show 0<p.support.card by omega)
  rcases many_in_centralizer gen tc tt (by simpa using below) x₀ hasPair (by simpa using room) with
    many|⟨U,size,family⟩
  · exact Or.inl (by simpa only [Fintype.card_fin] using many)
  · exact Or.inr ⟨t,x₀,U,ne,tt,tc,Perm.mem_support.mp hx,by simpa using size,
      by simpa only [Fintype.card_fin] using family⟩

end BabaiSeressBrayEven

#print axioms BabaiSeressBrayEven.centralizer_or_many_fixed
#print axioms BabaiSeressBrayEven.pin_in_centralizer
#print axioms BabaiSeressBrayEven.many_in_centralizer
#print axioms BabaiSeressBrayEven.many_from_arbitrary_generators
