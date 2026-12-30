import A301858Composite

/-! Exact elementary bookkeeping for Gauss's and Jacobi's representation counts.
The external identities and Watkins's discriminant bounds are explicit hypotheses. -/
namespace A301858Class
open A301858Prime A301858Composite

abbrev PairRep (N : ℕ) := {p : ℤ × ℤ // p.1^2+p.2^2=(N:ℤ)}
abbrev TripleRep (N : ℕ) := {p : ℤ × ℤ × ℤ // p.1^2+p.2.1^2+p.2.2^2=(N:ℤ)}
abbrev FullRep (N : ℕ) := {t : TripleRep N // t.val.1≠0 ∧ t.val.2.1≠0 ∧ t.val.2.2≠0}

private theorem coord_bounds {x : ℤ} {N : ℕ} (h : x^2≤(N:ℤ)) : -(N:ℤ)≤x ∧ x≤N := by
  constructor
  · by_contra! bad
    have : x≤-(N:ℤ)-1 := by omega
    nlinarith [sq_nonneg (x+1)]
  · by_contra! bad
    have : (N:ℤ)+1≤x := by omega
    nlinarith [sq_nonneg (x-1)]

private instance (N : ℕ) : Finite (TripleRep N) := by
  let I : Set ℤ := Set.Icc (-(N:ℤ)) (N:ℤ)
  have h : (I ×ˢ (I ×ˢ I)).Finite := (Set.finite_Icc ..).prod ((Set.finite_Icc ..).prod (Set.finite_Icc ..))
  apply (h.subset (t:= {p : ℤ × ℤ × ℤ | p.1^2+p.2.1^2+p.2.2^2=(N:ℤ)}) ?_).to_subtype
  rintro ⟨x,y,z⟩ h
  change x^2+y^2+z^2=(N:ℤ) at h
  exact ⟨coord_bounds (by nlinarith [sq_nonneg y,sq_nonneg z]),
    coord_bounds (by nlinarith [sq_nonneg x,sq_nonneg z]),
    coord_bounds (by nlinarith [sq_nonneg x,sq_nonneg y])⟩

private theorem two_ne_square {n : ℕ} (ho : n%2=1) (x : ℤ) : x^2≠2*(n:ℤ) := by
  intro h
  have e : (x^2)%4=2 := by omega
  rw [pow_two, Int.mul_emod] at e
  rcases (show x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 by omega) with h|h|h|h <;> rw [h] at e <;> contradiction

private def embed {N : ℕ} (p : Fin 3 × PairRep N) : TripleRep N :=
  if p.1=0 then ⟨(0,p.2.val.1,p.2.val.2),by simpa using p.2.property⟩
  else if p.1=1 then ⟨(p.2.val.1,0,p.2.val.2),by simpa using p.2.property⟩
  else ⟨(p.2.val.1,p.2.val.2,0),by simpa using p.2.property⟩

private theorem coords_ne {N : ℕ} (hs : ∀ x : ℤ, x^2≠(N:ℤ)) {a b : ℤ} (hab : a^2+b^2=(N:ℤ)) :
    a≠0 ∧ b≠0 := by
  constructor
  · rintro rfl
    exact hs b (by simpa using hab)
  · rintro rfl
    exact hs a (by simpa using hab)

private theorem inject_embed {N : ℕ} (hs : ∀ x : ℤ, x^2≠(N:ℤ)) : Function.Injective (@embed N) := by
  rintro ⟨i,⟨⟨a,b⟩,hab⟩⟩ ⟨j,⟨⟨c,d⟩,hcd⟩⟩ e
  obtain ⟨ha,hb⟩ := coords_ne hs hab
  obtain ⟨hc,hd⟩ := coords_ne hs hcd
  have eq := congrArg Subtype.val e
  fin_cases i <;> fin_cases j <;> simp_all [embed, Prod.ext_iff]

private def joinParts (N : ℕ) : (Fin 3 × PairRep N) ⊕ FullRep N → TripleRep N :=
  Sum.elim embed Subtype.val

private theorem join_bijective {N : ℕ} (hs : ∀ x : ℤ, x^2≠(N:ℤ)) :
    Function.Bijective (joinParts N) := by
  have disj (p : Fin 3 × PairRep N) (t : FullRep N) : embed p ≠ t.val := by
    obtain ⟨i,p⟩ := p
    obtain ⟨t,hx,hy,hz⟩ := t
    intro e
    fin_cases i
    · exact hx (congrArg (fun v : TripleRep N => v.val.1) e.symm)
    · exact hy (congrArg (fun v : TripleRep N => v.val.2.1) e.symm)
    · exact hz (congrArg (fun v : TripleRep N => v.val.2.2) e.symm)
  constructor
  · rintro (a|a) (b|b) e
    · exact congrArg Sum.inl (inject_embed hs e)
    · exact (disj a b e).elim
    · exact (disj b a e.symm).elim
    · exact congrArg Sum.inr (Subtype.ext e)
  · rintro ⟨⟨x,y,z⟩,h⟩
    change x^2+y^2+z^2=(N:ℤ) at h
    by_cases hx : x=0
    · subst x
      exact ⟨.inl (0,⟨(y,z),by simpa using h⟩),rfl⟩
    by_cases hy : y=0
    · subst y
      exact ⟨.inl (1,⟨(x,z),by simpa using h⟩),rfl⟩
    by_cases hz : z=0
    · subst z
      exact ⟨.inl (2,⟨(x,y),by simpa using h⟩),rfl⟩
    exact ⟨.inr ⟨⟨(x,y,z),h⟩,hx,hy,hz⟩,rfl⟩

/-- All signs and orderings are retained. A representation with zero has one
zero coordinate when N is not a square. -/
theorem ordered_count {N : ℕ} (hs : ∀ x : ℤ, x^2≠(N:ℤ)) :
    Nat.card (TripleRep N) = 3*Nat.card (PairRep N)+Nat.card (FullRep N) := by
  let e := Equiv.ofBijective (joinParts N) (join_bijective hs)
  let _ : Finite (PairRep N) := Finite.of_injective (fun p : PairRep N => embed (0,p))
    (by intro a b eq; exact congrArg Prod.snd (inject_embed hs eq))
  simpa [Nat.card_sum,Nat.card_prod] using (Nat.card_congr e).symm

theorem full_iff {N : ℕ} : PositiveThree (N:ℤ) ↔ 0<Nat.card (FullRep N) := by
  rw [Nat.card_pos_iff]
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,h⟩
    exact ⟨⟨⟨⟨(x,y,z),h.symm⟩,hx,hy,hz⟩⟩,inferInstance⟩
  · rintro ⟨⟨⟨⟨⟨x,y,z⟩,h⟩,hx,hy,hz⟩⟩,_⟩
    exact ⟨x,y,z,hx,hy,hz,h.symm⟩

/-- `h` is the ordinary class number at -8n when the Gauss identity below is
supplied. Both external count formulas remain visible in the theorem. -/
theorem class_criterion {n h : ℕ} (ho : n%2=1)
    (gauss : Nat.card (TripleRep (2*n))=12*h)
    (jacobi : Nat.card (PairRep (2*n))=4*2^n.primeFactors.card) :
    PositiveThree (2*(n:ℤ)) ↔ 2^n.primeFactors.card<h := by
  have hs : ∀ x : ℤ, x^2≠((2*n:ℕ):ℤ) := by simpa using two_ne_square ho
  have c := ordered_count hs
  rw [gauss,jacobi] at c
  rw [show 2*(n:ℤ)=((2*n:ℕ):ℤ) by simp, full_iff]
  omega

/-- Exact number of signed ordered representations having no zero coordinate,
given the two classical representation-count identities. -/
theorem full_count_formula {n h : ℕ} (ho : n%2=1)
    (gauss : Nat.card (TripleRep (2*n))=12*h)
    (jacobi : Nat.card (PairRep (2*n))=4*2^n.primeFactors.card) :
    Nat.card (FullRep (2*n))=12*(h-2^n.primeFactors.card) := by
  have hs : ∀ x : ℤ, x^2≠((2*n:ℕ):ℤ) := by simpa using two_ne_square ho
  have c := ordered_count hs
  rw [gauss,jacobi] at c
  omega

private theorem minimum_product {n : ℕ} (sf : Squarefree n)
    (split : ∀ p ∈ n.primeFactors, p%4=1) (pos : 0<n.primeFactors.card) :
    5*13^(n.primeFactors.card-1) ≤ n := by
  classical
  have lower {p} (hp : p∈n.primeFactors) : 5≤p := by
    have pp := Nat.prime_of_mem_primeFactors hp
    have hm := split p hp
    by_contra! bad
    interval_cases p <;> first | omega | norm_num at pp
  have nextPrime {p} (hp : p∈n.primeFactors) (ne : p≠5) : 13≤p := by
    have pp := Nat.prime_of_mem_primeFactors hp
    have hm := split p hp
    by_contra! bad
    interval_cases p <;> first | omega | norm_num at pp
  obtain ⟨a, ha, rest⟩ : ∃ a∈n.primeFactors, ∀ p∈n.primeFactors.erase a, p≠5 := by
    by_cases h5 : 5∈n.primeFactors
    · exact ⟨5,h5,fun p hp => (Finset.mem_erase.mp hp).1⟩
    · obtain ⟨a,ha⟩ := Finset.card_pos.mp pos
      refine ⟨a,ha,?_⟩
      rintro _ hp rfl
      exact h5 (Finset.mem_erase.mp hp).2
  calc
    _ = 5*(∏ _p ∈ n.primeFactors.erase a, (13:ℕ)) := by simp [Finset.card_erase_of_mem ha]
    _ ≤ a*(∏ p ∈ n.primeFactors.erase a, p) := Nat.mul_le_mul (lower ha)
      (Finset.prod_le_prod' fun p hp => nextPrime (Finset.mem_erase.mp hp).2 (rest p hp))
    _ = n := by
      simpa only [id_eq, Nat.prod_primeFactors_of_squarefree sf] using
        n.primeFactors.mul_prod_erase id ha

/-- Maximal absolute fundamental discriminants for class numbers 1, 2, 4,
8, 16, 32 and 64 from Table 4 of Watkins (2004). -/
def watkinsCap : ℕ → ℕ
  | 0 => 163 | 1 => 427 | 2 => 1555 | 3 => 6307 | 4 => 31243
  | 5 => 164803 | 6 => 693067 | _ => 0

/-- Instance for at most six different prime factors. Gauss, Jacobi and
Watkins are arguments. All bounds on split prime products and the end cases
are proved inside Lean. -/
theorem at_most_six {n h : ℕ} (lo : 65<n) (hm : n%12=5) (sf : Squarefree n)
    (split : ∀ p ∈ n.primeFactors, p%4=1) (six : n.primeFactors.card≤6)
    (gauss : Nat.card (TripleRep (2*n))=12*h)
    (jacobi : Nat.card (PairRep (2*n))=4*2^n.primeFactors.card)
    (watkins : ∀ k≤6, h=2^k → 8*n≤watkinsCap k) :
    PositiveThree (2*(n:ℤ)) := by
  by_cases hi : n≤578
  · exact A301858Composite.small lo hi hm
  have ho : n%2=1 := by omega
  have eqv := class_criterion ho gauss jacobi
  apply eqv.mpr
  by_contra! bad
  have hs : ∀ x : ℤ, x^2≠((2*n:ℕ):ℤ) := by simpa using two_ne_square ho
  have ct := ordered_count hs
  rw [gauss,jacobi] at ct
  have eq : h=2^n.primeFactors.card := by omega
  have cap := watkins _ six eq
  by_cases pos : 0<n.primeFactors.card
  · have lower := minimum_product sf split pos
    generalize n.primeFactors.card=k at six cap lower pos
    interval_cases k <;> norm_num [watkinsCap] at cap lower <;> omega
  · rw [show n.primeFactors.card=0 by omega] at cap
    norm_num [watkinsCap] at cap
    omega

/-- A strictly reduced non-ambiguous binary form [a, 2b, c] at discriminant
-8n, expressed in the integer factorization of Grube's criterion. -/
def StrictForm (n : ℕ) : Prop :=
  ∃ a b c : ℕ, 0<b ∧ 2*b<a ∧ a<c ∧ a*c=2*n+b^2

private theorem factors {m : ℕ} (hm : 1 < m) (np : ¬m.Prime) :
    ∃ u v : ℕ, u.Prime ∧ u≤v ∧ u*v=m := by
  refine ⟨m.minFac,m/m.minFac,Nat.minFac_prime (by omega),Nat.minFac_le_div (by omega) np,?_⟩
  exact Nat.mul_div_cancel' (Nat.minFac_dvd _)

theorem form_of_double_succ_composite {n : ℕ} (lo : 65<n) (hm : n%12=5)
    (np : ¬(2*n+1).Prime) : StrictForm n := by
  obtain ⟨u,v,pp,le,fac⟩ := factors (by omega : 1<2*n+1) np
  have big : 2<u := by
    by_contra! hu
    have : u=2 := by have := pp.two_le; omega
    subst u
    omega
  have lt : u<v := by
    by_contra! h
    have hv : v=u := by omega
    rw [hv] at fac
    have sq : (u*u)%3=2 := by omega
    rw [Nat.mul_mod] at sq
    rcases (show u%3=0 ∨ u%3=1 ∨ u%3=2 by omega) with e|e|e <;> rw [e] at sq <;> contradiction
  exact ⟨u,1,v,by decide,by omega,lt,by simpa using fac⟩

theorem form_of_add_two_composite {n : ℕ} (lo : 65<n) (hm : n%12=5)
    (np : ¬(n+2).Prime) : StrictForm n := by
  obtain ⟨u,v,pp,le,fac⟩ := factors (by omega : 1<n+2) np
  have big : 4<u := by
    by_contra! hu
    interval_cases u <;> first | omega | norm_num at pp
  exact ⟨u,2,2*v,by decide,by omega,by omega,by nlinarith [fac]⟩

/-- Both factor tests must fail if there is no strict Grube form. -/
theorem two_primes_necessary {n : ℕ} (lo : 65<n) (hm : n%12=5) (noForm : ¬StrictForm n) :
    (2*n+1).Prime ∧ (n+2).Prime := by
  constructor
  · by_contra h
    exact noForm (form_of_double_succ_composite lo hm h)
  · by_contra h
    exact noForm (form_of_add_two_composite lo hm h)

/-- A uniform product bound that uses the five smallest eligible primes
and bounds every further factor below by 41. -/
theorem split_product {n : ℕ} (sf : Squarefree n) (split : ∀ p ∈ n.primeFactors, p%4=1)
    (hk : 5≤n.primeFactors.card) : 1185665*41^(n.primeFactors.card-5)≤n := by
  classical
  let s := n.primeFactors
  let a : Finset ℕ := {5,13,17,29,37}
  have ac : a.card=5 := by decide
  have ap : (∏ p ∈ a, p)=1185665 := by decide
  have small : ∀ p : Fin 41, p.val.Prime → p.val%4=1 → p.val∈a := by decide +kernel
  have large {p} (hp : p∈s\a) : 41≤p := by
    obtain ⟨h,ne⟩ := Finset.mem_sdiff.mp hp
    by_contra! lt
    exact ne (small ⟨p,lt⟩ (Nat.prime_of_mem_primeFactors h) (split p h))
  have hmiss : (∏ p ∈ a\s, p)≤41^(a\s).card := by
    calc
      _ ≤ ∏ _p ∈ a\s, (41:ℕ) := Finset.prod_le_prod' fun p hp => by
        have h := (Finset.mem_sdiff.mp hp).1
        simp [a] at h
        omega
      _ = _ := by simp
  have hhigh : 41^(s\a).card≤(∏ p ∈ s\a, p) := by
    calc
      _ = ∏ _p ∈ s\a, (41:ℕ) := by simp
      _ ≤ _ := Finset.prod_le_prod' fun _ hp => large hp
  have cs := s.card_sdiff_add_card_inter a
  have ca := a.card_sdiff_add_card_inter s
  rw [Finset.inter_comm a s] at ca
  have hc : (a\s).card+(n.primeFactors.card-5)=(s\a).card := by
    change 5 ≤ s.card at hk
    change (a \ s).card + (s.card-5) = (s \ a).card
    omega
  have prs := s.prod_inter_mul_prod_sdiff a id
  have pra := a.prod_inter_mul_prod_sdiff s id
  simp only [id_eq, Finset.inter_comm a s] at prs pra
  rw [← ap,← pra]
  calc
    _ ≤ (∏ p ∈ s∩a,p)*41^(a\s).card*41^(n.primeFactors.card-5) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmiss)
    _ = (∏ p ∈ s∩a,p)*41^(s\a).card := by rw [mul_assoc, ← pow_add,hc]
    _ ≤ (∏ p ∈ s∩a,p)*(∏ p ∈ s\a,p) := Nat.mul_le_mul_left _ hhigh
    _ = n := prs.trans (Nat.prod_primeFactors_of_squarefree sf)

/-- Exact consequences of the numerical classification and the retained
growth bound in Kimura's 2026 preprint. These are external hypotheses. -/
def RecentBounds (n h : ℕ) : Prop :=
  (h≤2000 → 8*n≤1062350083) ∧
  (∀ t : ℕ, 1650000000000000*16^t≤8*n → 2000*2^t≤h)

theorem many_factors {n h : ℕ} (sf : Squarefree n) (split : ∀ p∈n.primeFactors, p%4=1)
    (seven : 7≤n.primeFactors.card) (hb : RecentBounds n h) : 2^n.primeFactors.card<h := by
  have lb := split_product sf split (by omega)
  let k := n.primeFactors.card
  change 7≤k at seven
  change 1185665*41^(k-5)≤n at lb
  change 2^k<h
  by_cases ten : k≤10
  · have minPow : (41:ℕ)^2≤41^(k-5) := Nat.pow_le_pow_right (by decide) (by omega)
    have low := Nat.mul_le_mul_left 1185665 minPow
    norm_num at low
    by_contra! hle
    have h2 : (2:ℕ)^k≤2^10 := Nat.pow_le_pow_right (by decide) ten
    have hn := hb.1 (by norm_num at h2; omega)
    omega
  · let t := k-11
    have hk : k=11+t := by dsimp [t]; omega
    have sub : k-5=6+t := by omega
    rw [sub, pow_add] at lb
    have powers : (16:ℕ)^t≤41^t := Nat.pow_le_pow_left (by decide) _
    have need : 1650000000000000*16^(t+1)≤8*n := by
      rw [pow_succ]
      norm_num at lb
      omega
    have boost := hb.2 (t+1) need
    rw [hk,pow_add]
    rw [pow_succ] at boost
    have powpos : 0<(2:ℕ)^t := pow_pos (by decide) t
    norm_num
    omega

/-- A full implication for the *original* H2. The classical counts and
discriminant bounds are arguments. This is a research bridge, not a proof
without those inputs. -/
theorem H2_of_class_number_inputs
    (inputs : ∀ n : ℕ, 65<n → n%12=5 → Squarefree n → (∀ p∈n.primeFactors, p%4=1) →
      ∃ h : ℕ, Nat.card (TripleRep (2*n))=12*h ∧
        Nat.card (PairRep (2*n))=4*2^n.primeFactors.card ∧
        (∀ k≤6, h=2^k → 8*n≤watkinsCap k) ∧ RecentBounds n h) :
    OMA.R_oeis_a301858_R1.H2 := by
  rw [A301858Squarefree.H2_iff_squarefree_split]
  intro n _ lo hm sf split
  obtain ⟨h,gauss,jacobi,watkins,recent⟩ := inputs n lo hm sf split
  by_cases six : n.primeFactors.card≤6
  · exact at_most_six lo hm sf split six gauss jacobi watkins
  · exact (class_criterion (by omega) gauss jacobi).mpr (many_factors sf split (by omega) recent)

end A301858Class
#print axioms A301858Class.ordered_count
#print axioms A301858Class.full_iff
#print axioms A301858Class.class_criterion
#print axioms A301858Class.full_count_formula
#print axioms A301858Class.at_most_six
#print axioms A301858Class.form_of_double_succ_composite
#print axioms A301858Class.form_of_add_two_composite
#print axioms A301858Class.two_primes_necessary
#print axioms A301858Class.split_product
#print axioms A301858Class.many_factors
#print axioms A301858Class.H2_of_class_number_inputs

