import BabaiSeressPrimeBlocks

/-! # Producing mutually noncommuting conjugates without changing the marked action -/

namespace BabaiSeressForkedEdges

open Equiv Equiv.Perm Function Finset BabaiSeressDiameterTransfer BabaiSeressIsolatedCycles
open scoped Classical

variable {X P : Type*} [Fintype X] [DecidableEq X] [Fintype P]

/-- Each conjugator fixes all the marked points and the first edge. Its choice of the
next vertex separates every two conjugates by the value of their products at one point. -/
theorem forked_conjugates {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    (v : P ⊕ Fin 3 ↪ X) (room : Fintype.card P+5≤Fintype.card X)
    (a : Perm P) (g : alternatingGroup X) {L : ℕ} (cost : Short S L g)
    (pins : ∀ i, g.val (v (.inl i))=v (.inl (a i)))
    (first : g.val (v (.inr 0))=v (.inr 1)) (second : g.val (v (.inr 1))=v (.inr 2)) :
    ∃ w : Rest v → alternatingGroup X,
      (∀ t, IsConj g (w t) ∧ Short S (2*Fintype.card X^(Fintype.card P+3)+L) (w t) ∧
        (∀ i, (w t).val (v (.inl i))=v (.inl (a i))) ∧
        (w t).val (v (.inr 0))=v (.inr 1) ∧ (w t).val (v (.inr 1))=t.val) ∧
      ∀ t u, t≠u → ¬Commute (w t) (w u) := by
  classical
  let x := v (.inr 0)
  let y := v (.inr 1)
  let z := v (.inr 2)
  let K := Fintype.card X^(Fintype.card P+3)
  have get (t : Rest v) : ∃ h : alternatingGroup X, Short S K h ∧
      (∀ i, h.val (v (.inl i))=v (.inl i)) ∧ h.val x=x ∧ h.val y=y ∧ h.val z=t.val := by
    let b := swap z t.val
    let target := v.trans b.toEmbedding
    obtain ⟨k,hk⟩ := BabaiSeressMatchingAverage.tuple_transporter (by simpa using room) v target
    obtain ⟨h,hh,eq⟩ := short_transporter gen v k
    have hit (i) : h.val (v i)=b (v i) := DFunLike.congr_fun (eq.trans hk) i
    have nz (i) : v i≠t.val := fun same => t.2 (mem_map.mpr ⟨i,mem_univ _,same⟩)
    have fix (i) (ne : i≠Sum.inr (2:Fin 3)) : h.val (v i)=v i :=
      (hit i).trans (swap_apply_of_ne_of_ne (v.injective.ne ne) (nz i))
    refine ⟨h,short_mono ?_ hh,fun i => fix _ (by simp),fix _ (fun eq => (by decide : (0:Fin 3)≠2) (Sum.inr.inj eq)),fix _ (fun eq => (by decide : (1:Fin 3)≠2) (Sum.inr.inj eq)),?_⟩
    · rw [Fintype.card_embedding_eq]; simpa only [K,Fintype.card_sum,Fintype.card_fin] using Nat.descFactorial_le_pow (Fintype.card X) (Fintype.card (P ⊕ Fin 3))
    · exact (hit (.inr 2)).trans (swap_apply_left ..)
  choose h hc hp hx hy hz using get
  let w (t : Rest v) := h t*g*(h t)⁻¹
  have action (t : Rest v) (i : X) (fixed : (h t).val i=i) : (w t).val i=(h t).val (g.val i) := by
    change (h t).val (g.val ((h t).val.symm i))=_
    rw [show (h t).val.symm i=i from (congrArg (h t).val.symm fixed).symm.trans ((h t).val.symm_apply_apply _)]
  have e1 (t) : (w t).val x=y := (action t x (hx t)).trans ((congrArg (h t).val first).trans (hy t))
  have e2 (t) : (w t).val y=t.val := (action t y (hy t)).trans ((congrArg (h t).val second).trans (hz t))
  refine ⟨w,fun t => ⟨isConj_iff.mpr ⟨h t,rfl⟩,?_,fun i => (action t _ (hp t i)).trans ((congrArg (h t).val (pins i)).trans (hp t (a i))),e1 t,e2 t⟩,?_⟩
  · have bound := short_mul (short_mul (hc t) cost) (short_inv (hc t))
    simpa only [K,show K+L+K=2*K+L by omega] using bound
  · intro t u ne comm
    have eq := congrArg (fun p : alternatingGroup X => p.val x) comm.eq
    change (w t).val ((w u).val x)=(w u).val ((w t).val x) at eq
    rw [e1,e1,e2,e2] at eq
    exact ne (Subtype.ext eq)

/-- Any prescribed odd-order action on a bounded tuple has a short odd-order lift
which acts by the prescribed permutation itself. -/
theorem exact_odd_lift {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    (v : P ↪ X) (a : Perm P) (odd : Odd (orderOf a)) (room : Fintype.card P+2≤Fintype.card X) :
    ∃ g : alternatingGroup X, Odd (orderOf g) ∧
      Short S (orderOf a*Fintype.card X^(Fintype.card P+1)) g ∧ ∀ i, g.val (v i)=v (a i) := by
  obtain ⟨t,ht⟩ := BabaiSeressMatchingAverage.tuple_transporter room v (a.toEmbedding.trans v)
  obtain ⟨u,uc,ue⟩ := short_transporter gen v t
  have step (i) : u.val (v i)=v (a i) := DFunLike.congr_fun (ue.trans ht) i
  have short : Short S (Fintype.card X^Fintype.card P) u := short_mono (by rw [Fintype.card_embedding_eq]; exact Nat.descFactorial_le_pow ..) uc
  let e := 2^(orderOf u).factorization 2
  have ep : 0<e := pow_pos (by decide) _
  have cost : e≤Fintype.card X := by
    simpa only [e, Subgroup.orderOf_coe] using BabaiSeressPrimeFreeGenerators.prime_part_le_degree u.val 2 (by omega)
  have uodd : Odd (orderOf (u^e)) := by
    rw [orderOf_pow_of_dvd ep.ne' (show e∣orderOf u from Nat.ordProj_dvd ..),← Nat.not_even_iff_odd,even_iff_two_dvd]
    exact Nat.not_dvd_ordCompl Nat.prime_two (orderOf_pos u).ne'
  have cp : e.Coprime (orderOf a) := odd.coprime_two_left.pow_left _
  obtain ⟨j,hj⟩ := exists_pow_eq_self_of_coprime (x := a) cp
  let k := j%orderOf (a^e)
  have back : (a^e)^k=a := (pow_mod_orderOf ..).trans hj
  have kb : k≤orderOf a := (Nat.mod_lt _ (orderOf_pos _)).le.trans (Nat.le_of_dvd (orderOf_pos a) (orderOf_pow_dvd e))
  have power (d : ℕ) : Short S (d*Fintype.card X^Fintype.card P) (u^d) := by
    induction d with
    | zero => intro x; simp
    | succ d ih => simpa only [Nat.succ_mul,pow_succ] using short_mul ih short
  have total : e*k*Fintype.card X^Fintype.card P≤orderOf a*Fintype.card X^(Fintype.card P+1) := by
    rw [Nat.mul_comm e k,Nat.mul_assoc,pow_succ']; gcongr
  have acts (d : ℕ) (i : P) : (u^d).val (v i)=v ((a^d) i) := by
    induction d generalizing i with
    | zero => rfl
    | succ d ih => simpa only [pow_succ,Subgroup.coe_mul,mul_apply,step] using ih (a i)
  refine ⟨u^(e*k),?_,short_mono total (power _),fun i => ?_⟩
  · rw [pow_mul]; exact uodd.of_dvd_nat (orderOf_pow_dvd k)
  · simpa only [pow_mul,back] using acts (e*k) i

/-- Every generating set supplies a single odd conjugacy class, carrying a prescribed
seven-cycle, with at least `n-10` pairwise noncommuting short representatives. -/
theorem seven_forks {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    (v : Fin 7 ⊕ Fin 3 ↪ X) (room : 12≤Fintype.card X) :
    ∃ (g : alternatingGroup X) (w : Rest v → alternatingGroup X),
      Odd (orderOf g) ∧ Fintype.card (Rest v)=Fintype.card X-10 ∧
      (∀ t, IsConj g (w t) ∧ Short S (2*Fintype.card X^10+21*Fintype.card X^11) (w t) ∧
        (∀ i, (w t).val (v (.inl i))=v (.inl (finRotate 7 i))) ∧
        (w t).val (v (.inr 0))=v (.inr 1) ∧ (w t).val (v (.inr 1))=t.val) ∧
      ∀ t u, t≠u → ¬Commute (w t) (w u) := by
  let a := (finRotate 7).sumCongr (finRotate 3)
  have kill7 : finRotate 7^21=1 := by rw [show (21:ℕ)=7*3 by decide,pow_mul,show finRotate 7^7=1 by decide,one_pow]
  have kill3 : finRotate 3^21=1 := by rw [show (21:ℕ)=3*7 by decide,pow_mul,show finRotate 3^3=1 by decide,one_pow]
  have both : (finRotate 7,finRotate 3)^21=1 := Prod.ext kill7 kill3
  have kill : a^21=1 := by
    change ((sumCongrHom (Fin 7) (Fin 3)) (finRotate 7,finRotate 3))^21=1
    rw [←map_pow,both,map_one]
  have divides : orderOf a∣21 := orderOf_dvd_of_pow_eq_one kill
  have oc : orderOf a≤21 := Nat.le_of_dvd (by decide) divides
  obtain ⟨g,go,cost,acts⟩ := exact_odd_lift gen v a ((by decide : Odd 21).of_dvd_nat divides) (by simpa using room)
  have b : Short S (21*Fintype.card X^11) g := short_mono (Nat.mul_le_mul_right (Fintype.card X^11) oc) (by simpa using cost : Short S (orderOf a*Fintype.card X^11) g)
  obtain ⟨w,all,nc⟩ := forked_conjugates gen v (by simpa using room) (finRotate 7) g b (fun i => acts (.inl i)) (acts (.inr 0)) (acts (.inr 1))
  refine ⟨g,w,go,?_,by simpa only [Fintype.card_fin] using all,nc⟩
  rw [Fintype.card_subtype_compl (fun x => x∈univ.map v),Fintype.card_coe,card_map,card_univ]; simp

end BabaiSeressForkedEdges

#print axioms BabaiSeressForkedEdges.forked_conjugates
#print axioms BabaiSeressForkedEdges.exact_odd_lift
#print axioms BabaiSeressForkedEdges.seven_forks
