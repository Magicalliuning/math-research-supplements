import BabaiSeressPrimeEdges
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# 循环子群与短共轭交集

每个素数阶只考察一个源子群。若目标阿贝尔群不传递，或含有非平凡的合数阶
元素，通过同时避开相应有向边，可以用原生成集的多项式长度共轭元排除交集。
-/

namespace BabaiSeressCyclicIntersection

open Equiv Equiv.Perm Finset BabaiSeressDiameterTransfer BabaiSeressPrimeEdges
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem few_primes (H : Subgroup (Perm X)) (room : 2≤Fintype.card X) :
    (Nat.card H).primeFactors.card < Fintype.card X := by
  have divides : Nat.card H ∣ (Fintype.card X).factorial := by
    simpa [Nat.card_eq_fintype_card,Fintype.card_perm] using H.card_subgroup_dvd_card
  have inc : (Nat.card H).primeFactors ⊆ Icc 2 (Fintype.card X) := by
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    exact mem_Icc.mpr ⟨pr.two_le,pr.dvd_factorial.mp ((Nat.dvd_of_mem_primeFactors hp).trans divides)⟩
  have sz := card_le_card inc
  rw [Nat.card_Icc] at sz
  omega

/-- In a cyclic group, a subgroup avoiding one representative of each
prime order is trivial. The prime orders refer to the source group. -/
theorem trivial_of_missing {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (J : Subgroup G) (b : (Nat.card G).primeFactors → G)
    (orders : ∀ i, orderOf (b i)=i.val) (miss : ∀ i, b i∉J) :
    ∀ z ∈ J, z=1 := by
  classical
  let _ := Fintype.ofFinite G
  intro z zj
  by_contra ne
  obtain ⟨p,pr,pd⟩ := Nat.exists_prime_and_dvd (fun o => ne (orderOf_eq_one_iff.mp o))
  let i : (Nat.card G).primeFactors := ⟨p,Nat.mem_primeFactors.mpr
    ⟨pr,pd.trans (orderOf_dvd_natCard z),Nat.card_pos.ne'⟩⟩
  let c := z^(orderOf z/p)
  have oc : orderOf c=p := orderOf_pow_orderOf_div (orderOf_pos z).ne' pd
  let T := univ.filter (fun a : G => a^p=1)
  let emb : Subgroup.zpowers c ↪ G := ⟨Subtype.val,Subtype.val_injective⟩
  have inc : univ.map emb ⊆ T := by
    intro a ha
    obtain ⟨u,_,rfl⟩ := mem_map.mp ha
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    exact orderOf_dvd_iff_pow_eq_one.mp (oc ▸ orderOf_dvd_of_mem_zpowers u.2)
  have sz : (univ.map emb).card=p := by
    rw [card_map,card_univ,Fintype.card_zpowers,oc]
  have same : univ.map emb=T := eq_of_subset_of_card_le inc (by
    rw [sz]
    exact IsCyclic.card_pow_eq_one_le pr.pos)
  have inT : b i ∈ T := mem_filter.mpr ⟨mem_univ _,by
    change b i^i.val=1
    rw [← orders i]
    exact pow_orderOf_eq_one _⟩
  obtain ⟨u,_,eq⟩ := mem_map.mp (same.symm ▸ inT)
  exact miss i (eq ▸ (Subgroup.zpowers_le.mpr (J.pow_mem zj _)) u.2)

theorem cyclic_of_missing {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    (room : 4≤Fintype.card X) (H K : Subgroup (Perm X)) [IsCyclic H]
    (abel : ∀ a ∈ K, ∀ b ∈ K, Commute a b)
    (miss : ∀ x : X, ∃ y : X, x≠y ∧ ∀ p : (Nat.card H).primeFactors,
      ∀ a ∈ K, a^p.val=1 → a x≠y) :
    ∃ h : alternatingGroup X, Short S (Fintype.card X^6) h ∧
      ∀ u ∈ H, (h : Perm X)*u*(h : Perm X)⁻¹ ∈ K → u=1 := by
  classical
  let P := (Nat.card H).primeFactors
  have prime (i : P) : i.val.Prime := Nat.prime_of_mem_primeFactors i.2
  have rep (i : P) : ∃ u : H, orderOf u=i.val := by
    have : Fact i.val.Prime := ⟨prime i⟩
    exact exists_prime_orderOf_dvd_card' i.val (Nat.dvd_of_mem_primeFactors i.2)
  choose b orders using rep
  have nontriv (i : P) : (b i : Perm X)≠1 := by
    intro eq
    have u : b i=1 := Subtype.ext eq
    have bad : i.val=1 := (orders i).symm.trans (by simp [u])
    exact (prime i).ne_one bad
  obtain ⟨h,hc,avoid⟩ := avoid_prime_edges gen room K abel P (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (few_primes H (by omega)) miss (fun i => (b i : Perm X)) nontriv
  let f := (MulAut.conj (h : Perm X)).toMonoidHom.comp H.subtype
  let J := K.comap f
  have absent (i : P) : b i∉J := by
    intro inside
    have power : b i^i.val=1 := by rw [← orders i]; exact pow_orderOf_eq_one _
    have fp : f (b i)^i.val=1 := by rw [← map_pow,power,map_one]
    apply avoid i (f (b i)) inside fp
    change ((h : Perm X)*(b i : Perm X)*(h : Perm X)⁻¹)*(h : Perm X)=_
    group
  refine ⟨h,hc,fun u hu hit => ?_⟩
  exact congrArg Subtype.val (trivial_of_missing J b orders absent (⟨u,hu⟩ : H) hit)

/-- A conjugator of cost at most `n^6` separates a cyclic source from
any intransitive abelian target. -/
theorem cyclic_into_intransitive {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    (room : 4≤Fintype.card X) (H K : Subgroup (Perm X)) [IsCyclic H]
    (abel : ∀ a ∈ K, ∀ b ∈ K, Commute a b)
    (miss : ∀ x : X, ∃ y : X, ∀ a ∈ K, a x≠y) :
    ∃ h : alternatingGroup X, Short S (Fintype.card X^6) h ∧
      ∀ u ∈ H, (h : Perm X)*u*(h : Perm X)⁻¹ ∈ K → u=1 :=
  cyclic_of_missing gen room H K abel (fun x => by
    obtain ⟨y,out⟩ := miss x
    exact ⟨y,by simpa using out 1 K.one_mem,fun _ a ak _ => out a ak⟩)

/-- An abelian target containing even a single nonidentity element of
nonprime order also has the missing pairs, including in a transitive action. -/
theorem cyclic_into_composite {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    (room : 4≤Fintype.card X) (H K : Subgroup (Perm X)) [IsCyclic H]
    (abel : ∀ a ∈ K, ∀ b ∈ K, Commute a b) (t : Perm X) (tk : t ∈ K)
    (ne : t≠1) (comp : ¬(orderOf t).Prime) :
    ∃ h : alternatingGroup X, Short S (Fintype.card X^6) h ∧
      ∀ u ∈ H, (h : Perm X)*u*(h : Perm X)⁻¹ ∈ K → u=1 := by
  classical
  apply cyclic_of_missing gen room H K abel
  intro x
  by_cases onto : ∀ y : X, ∃ c ∈ K, c x=y
  · have faithful {a b : Perm X} (ak : a ∈ K) (bk : b ∈ K) (atx : a x=b x) : a=b := by
      ext y
      obtain ⟨c,ck,rfl⟩ := onto y
      exact (congrArg (fun u : Perm X => u x) (abel a ak c ck).eq).trans
        ((congrArg c atx).trans (congrArg (fun u : Perm X => u x) (abel c ck b bk).eq))
    refine ⟨t x,fun e => ne (faithful tk K.one_mem e.symm),?_⟩
    intro p a ak ap hit
    have eq := faithful ak tk hit
    have divides := orderOf_dvd_of_pow_eq_one (eq ▸ ap)
    rcases (Nat.dvd_prime (Nat.prime_of_mem_primeFactors p.2)).mp divides with one|same
    · exact ne (orderOf_eq_one_iff.mp one)
    · exact comp (same.symm ▸ Nat.prime_of_mem_primeFactors p.2)
  · push Not at onto
    obtain ⟨y,miss⟩ := onto
    exact ⟨y,by simpa using miss 1 K.one_mem,fun _ a ak _ => miss a ak⟩

/-- A nonnormal subgroup generated by an element of prime order already
has a disjoint conjugate by one signed generator. -/
theorem prime_escape {G : Type*} [Group G] [Finite G] {S : Set G} (gen : Subgroup.closure S=⊤)
    (g : G) (prime : (orderOf g).Prime) (nn : ¬(Subgroup.zpowers g).Normal) :
    ∃ h : G, Short S 1 h ∧ ∀ u ∈ Subgroup.zpowers g,
      h*u*h⁻¹ ∈ Subgroup.zpowers g → u=1 := by
  classical
  let H := Subgroup.zpowers g
  have escape : ∃ h : G, Short S 1 h ∧ ∃ z ∈ H, h*z*h⁻¹∉H := by
    by_contra! stable
    apply nn
    apply Subgroup.normalizer_eq_top_iff.mp
    apply top_unique
    rw [← gen,Subgroup.closure_le]
    intro s hs
    apply Subgroup.mem_normalizer_iff.mpr
    intro z
    constructor
    · exact stable s (short_generator hs) z
    · intro hz
      simpa [mul_assoc] using stable s⁻¹ (short_inv (short_generator hs)) _ hz
  obtain ⟨h,hc,z,zh,miss⟩ := escape
  refine ⟨h,hc,fun u hu qu => ?_⟩
  by_contra ne
  have same : orderOf u=orderOf g :=
    ((Nat.dvd_prime prime).mp (orderOf_dvd_of_mem_zpowers hu)).resolve_left
      (fun e => ne (orderOf_eq_one_iff.mp e))
  have inc : Subgroup.zpowers u ≤ H := Subgroup.zpowers_le.mpr hu
  have eq : Subgroup.zpowers u=H := by
    by_contra n
    have lt : Subgroup.zpowers u < H := lt_of_le_of_ne inc n
    have strict : Nat.card (Subgroup.zpowers u) < Nat.card H :=
      Set.ncard_lt_ncard (show (Subgroup.zpowers u : Set G) ⊂ (H : Set G) from lt)
    rw [show H=Subgroup.zpowers g from rfl,Nat.card_zpowers,Nat.card_zpowers,same] at strict
    exact (lt_irrefl _) strict
  let Q := H.comap (MulAut.conj h).toMonoidHom
  have sub : Subgroup.zpowers u ≤ Q := Subgroup.zpowers_le.mpr qu
  exact miss (sub (eq.symm ▸ zh))

private theorem degree_lt_size (hn : 5≤Fintype.card X) :
    Fintype.card X < Nat.card (alternatingGroup X) := by
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [Nat.card_eq_fintype_card,card_alternatingGroup]
  let n := Fintype.card X
  have fac : n.factorial=n*(n-1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1≤n by omega)]
    rw [Nat.factorial_succ,Nat.sub_add_cancel (by omega)]
  have big := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_dvd_factorial (show 3≤n-1 by omega))
  norm_num at big
  have enough := Nat.mul_le_mul_left n big
  change n < n.factorial/2
  omega

/-- Uniform self-separation for every cyclic subgroup of an alternating
group. The cost is independent of its order and of the cost of its generator. -/
theorem cyclic_self_separation {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    (hn : 5≤Fintype.card X) (g : alternatingGroup X) :
    ∃ h : alternatingGroup X, Short S (Fintype.card X^6) h ∧
      ∀ u ∈ Subgroup.zpowers g, h*u*h⁻¹∈Subgroup.zpowers g → u=1 := by
  classical
  by_cases trivial : g=1
  · subst g
    exact ⟨1,fun x => by simp,fun u um _ => by simpa using um⟩
  by_cases prime : (orderOf g).Prime
  · have simple := alternatingGroup.isSimpleGroup (α := X) (by simpa)
    have pn : orderOf g≤Fintype.card X := prime.dvd_factorial.mp (by
      have d : orderOf (g : Perm X) ∣ Fintype.card (Perm X) := orderOf_dvd_card
      simpa [Fintype.card_perm] using d)
    have nn : ¬(Subgroup.zpowers g).Normal := by
      intro normal
      rcases normal.eq_bot_or_eq_top with bot|top
      · exact trivial (Subgroup.mem_bot.mp (bot ▸ Subgroup.mem_zpowers g))
      · have sz := Nat.card_zpowers g
        rw [top,Nat.card_congr Subgroup.topEquiv.toEquiv] at sz
        exact (degree_lt_size hn).not_ge (sz ▸ pn)
    obtain ⟨h,hc,sep⟩ := prime_escape gen g prime nn
    exact ⟨h,short_mono (Nat.succ_le_of_lt (pow_pos (by omega) _)) hc,sep⟩
  · let H := Subgroup.zpowers (g : Perm X)
    have abel (a : Perm X) (ha : a ∈ H) (b : Perm X) (hb : b ∈ H) : Commute a b := by
      obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
      obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
      exact ((Commute.refl (g : Perm X)).zpow_left k).zpow_right j
    have inH (u : alternatingGroup X) (hu : u ∈ Subgroup.zpowers g) : (u : Perm X)∈H := by
      obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
      exact H.zpow_mem (Subgroup.mem_zpowers _) _
    obtain ⟨h,hc,sep⟩ := cyclic_into_composite gen (by omega) H H abel g (Subgroup.mem_zpowers _)
      (fun e => trivial (Subtype.ext e)) (by simpa using prime)
    exact ⟨h,hc,fun u hu hit => Subtype.ext (sep u (inH u hu) (inH _ hit))⟩

/-- All `m²` products use the same conjugator. Only the initial `m` powers
of `g` are charged to the word budget. -/
theorem short_power_products {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    (hn : 5≤Fintype.card X) (g : alternatingGroup X) {L m : ℕ}
    (gc : Short S L g) (within : m≤orderOf g) :
    ∃ h : alternatingGroup X, Short S (Fintype.card X^6) h ∧
      Function.Injective (fun ij : Fin m × Fin m => g^ij.1.val*h*g^ij.2.val) ∧
      ∀ ij : Fin m × Fin m, Short S (2*(L*m)+Fintype.card X^6) (g^ij.1.val*h*g^ij.2.val) := by
  obtain ⟨h,hc,sep⟩ := cyclic_self_separation gen hn g
  have powers (j : ℕ) : Short S (L*j) (g^j) := by
    induction j with
    | zero => intro x; simp
    | succ j ih => simpa only [Nat.mul_succ,pow_succ] using short_mul ih gc
  have single {i j : Fin m} (e : g^i.val=g^j.val) : i=j := by
    apply Fin.ext
    exact pow_injOn_Iio_orderOf (i.isLt.trans_le within) (j.isLt.trans_le within) e
  let H := Subgroup.zpowers g
  have mem (j : Fin m) : g^j.val∈H := H.pow_mem (Subgroup.mem_zpowers _) _
  refine ⟨h,hc,?_,?_⟩
  · rintro ⟨a,b⟩ ⟨c,d⟩ eq
    change g^a.val*h*g^b.val=g^c.val*h*g^d.val at eq
    let u := g^b.val*(g^d.val)⁻¹
    have target : h*u*h⁻¹=(g^a.val)⁻¹*g^c.val := calc
      _ = (g^a.val)⁻¹*(g^a.val*h*g^b.val)*(g^d.val)⁻¹*h⁻¹ := by dsimp [u]; group
      _ = _ := by rw [eq]; group
    have one := sep u (H.mul_mem (mem b) (H.inv_mem (mem d)))
      (target.symm ▸ H.mul_mem (H.inv_mem (mem a)) (mem c))
    have bd : b=d := single (mul_inv_eq_one.mp one)
    subst d
    exact Prod.ext (single (mul_right_cancel (mul_right_cancel eq))) rfl
  · intro ij
    have short (i : Fin m) := short_mono (Nat.mul_le_mul_left L i.isLt.le) (powers i.val)
    apply short_mono _ (short_mul (short_mul (short ij.1) hc) (short ij.2))
    omega

end BabaiSeressCyclicIntersection

#print axioms BabaiSeressCyclicIntersection.trivial_of_missing
#print axioms BabaiSeressCyclicIntersection.cyclic_into_intransitive
#print axioms BabaiSeressCyclicIntersection.cyclic_into_composite
#print axioms BabaiSeressCyclicIntersection.prime_escape
#print axioms BabaiSeressCyclicIntersection.cyclic_self_separation
#print axioms BabaiSeressCyclicIntersection.short_power_products
