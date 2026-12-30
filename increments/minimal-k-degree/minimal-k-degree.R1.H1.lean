import OMAReductions.R_minimal_k_degree_R1
import Mathlib.Computability.PartrecCode

-- Step minimal-k-degree.R1.H1
-- Credit: @Magicalliuning (with Antigravity / Gemini)
-- Source: https://arxiv.org/abs/2611.38265
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/minimal-k-degree.R1.lean
-- Statement credit: @huynd2210.

/-!
# Existence of an optimal prefix-free decoder (`minimal-k-degree.R1.H1`)

Constructs an optimal prefix-free partial computable decoder `U : List Bool → Part (List Bool)`
directly using `Mathlib.Computability.PartrecCode`:
1. A unary self-delimiting header `1^e 0` prefixes the input `p` with the code index `e` of a
   `Nat.Partrec.Code`.
2. For each code `c`, a primitive-recursive bounded conflict filter ensures that `c` is accepted
   on `p` at step `t` only if no earlier step `s' < Nat.pair t (encode p)` halts on a prefix-
   comparable input `p'`. This guarantees `PrefixMachine U` unconditionally, while preserving
   exact simulation of every prefix-free machine `M` with constant overhead `encode c + 1`.
3. Surjectivity (`∀ s, ∃ p, s ∈ U p`) follows immediately by simulating the prefix-free
   length-prefixed identity decoder `1^{|s|} 0 s ↦ s`.
-/

namespace MinimalKDegreeR1H1

open OMA.S_minimal_k_degree

private lemma isPrefix_iff_take (p q : Bits) : p <+: q ↔ List.take p.length q = p := by
  constructor
  · rintro ⟨r, rfl⟩
    exact List.take_left
  · intro h
    refine ⟨List.drop p.length q, ?_⟩
    calc p ++ List.drop p.length q
        = List.take p.length q ++ List.drop p.length q := by rw [h]
      _ = q := List.take_append_drop p.length q

/-- Parse unary header `1^e 0` followed by payload `p`. -/
private def parseHeader : Bits → Option (ℕ × Bits)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (parseHeader rest).map fun ep => (ep.1 + 1, ep.2)

private lemma parseHeader_encode (e : ℕ) (p : Bits) :
    parseHeader (List.replicate e true ++ false :: p) = some (e, p) := by
  induction e with
  | zero => rfl
  | succ e ih =>
    simp [List.replicate_succ, parseHeader, ih]

private lemma parseHeader_prefix {u v : Bits} {e₁ e₂ : ℕ} {p₁ p₂ : Bits}
    (hu : parseHeader u = some (e₁, p₁)) (hv : parseHeader v = some (e₂, p₂))
    (hpre : u <+: v) : e₁ = e₂ ∧ p₁ <+: p₂ := by
  induction u generalizing v e₁ e₂ with
  | nil => simp [parseHeader] at hu
  | cons b u ih =>
    rcases hpre with ⟨r, rfl⟩
    cases b with
    | false =>
      simp only [parseHeader, Option.some.injEq, Prod.mk.injEq] at hu
      rcases hu with ⟨rfl, rfl⟩
      simp only [List.cons_append, parseHeader, Option.some.injEq, Prod.mk.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      exact ⟨rfl, ⟨r, rfl⟩⟩
    | true =>
      simp only [parseHeader, Option.map_eq_some_iff] at hu
      rcases hu with ⟨⟨e₁', p₁'⟩, hu', hpair1⟩
      rcases Prod.mk.inj hpair1 with ⟨rfl, rfl⟩
      simp only [List.cons_append, parseHeader, Option.map_eq_some_iff] at hv
      rcases hv with ⟨⟨e₂', p₂'⟩, hv', hpair2⟩
      rcases Prod.mk.inj hpair2 with ⟨rfl, rfl⟩
      obtain ⟨he, hp⟩ := ih hu' hv' ⟨r, rfl⟩
      exact ⟨congrArg Nat.succ he, hp⟩

private lemma parseHeader_eq_of_eq {u v : Bits} {e : ℕ} {p : Bits}
    (hu : parseHeader u = some (e, p)) (hv : parseHeader v = some (e, p)) : u = v := by
  induction u generalizing v e with
  | nil => simp [parseHeader] at hu
  | cons b u ih =>
    cases v with
    | nil => simp [parseHeader] at hv
    | cons b' v =>
      cases b <;> cases b'
      · simp only [parseHeader, Option.some.injEq, Prod.mk.injEq] at hu hv
        rw [hu.2, hv.2]
      · simp only [parseHeader, Option.some.injEq, Prod.mk.injEq, Option.map_eq_some_iff] at hu hv
        rcases hv with ⟨⟨e', _⟩, _, hpair⟩
        have := hpair.1
        omega
      · simp only [parseHeader, Option.some.injEq, Prod.mk.injEq, Option.map_eq_some_iff] at hu hv
        rcases hu with ⟨⟨e', _⟩, _, hpair⟩
        have := hpair.1
        omega
      · simp only [parseHeader, Option.map_eq_some_iff] at hu hv
        rcases hu with ⟨⟨e₁, p₁⟩, hu', hpair1⟩
        rcases hv with ⟨⟨e₂, p₂⟩, hv', hpair2⟩
        rcases Prod.mk.inj hpair1 with ⟨he1, rfl⟩
        rcases Prod.mk.inj hpair2 with ⟨he2, hp2⟩
        subst hp2
        have : e₁ = e₂ := by omega
        subst this
        exact congrArg (true :: ·) (ih hu' hv')

private lemma primrec_parseHeader : Primrec parseHeader := by
  have hstep : Primrec₂ (fun (_ : Bits) (t : Bool × Bits × Option (ℕ × Bits)) =>
      bif t.1 then Option.map (fun ep : ℕ × Bits => (ep.1 + 1, ep.2)) t.2.2 else some (0, t.2.1)) := by
    change Primrec (fun x : Bits × (Bool × Bits × Option (ℕ × Bits)) =>
      bif x.2.1 then Option.map (fun ep : ℕ × Bits => (ep.1 + 1, ep.2)) x.2.2.2 else some (0, x.2.2.1))
    refine Primrec.cond (Primrec.fst.comp Primrec.snd) ?_ ?_
    · refine Primrec.option_map (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) ?_
      change Primrec (fun x : (Bits × (Bool × Bits × Option (ℕ × Bits))) × (ℕ × Bits) =>
        (x.2.1 + 1, x.2.2))
      exact Primrec.pair (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)
    · exact Primrec.option_some.comp
        (Primrec.pair (Primrec.const 0) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have hrec := Primrec.list_rec Primrec.id (Primrec.const (none : Option (ℕ × Bits))) hstep
  refine hrec.of_eq fun u => ?_
  induction u with
  | nil => rfl
  | cons b l ih =>
    cases b
    · rfl
    · exact congrArg (Option.map fun ep : ℕ × Bits => (ep.1 + 1, ep.2)) ih

private lemma primrec_nat_pair : Primrec₂ Nat.pair := by
  have h : Primrec (fun p : ℕ × ℕ => Encodable.encode p) := Primrec.encode
  exact h.of_eq fun _ => rfl

private lemma primrec_ofNat_code : Primrec (Denumerable.ofNat Nat.Partrec.Code) := by
  have h : Primrec (fun n : ℕ =>
      @Option.casesOn Nat.Partrec.Code (fun _ => Nat.Partrec.Code)
        (Encodable.decode (α := Nat.Partrec.Code) n) Nat.Partrec.Code.zero id) := by
    refine Primrec.option_casesOn (Primrec.decode (α := Nat.Partrec.Code))
      (Primrec.const Nat.Partrec.Code.zero) (Primrec.to₂ Primrec.snd)
  refine h.of_eq fun n => ?_
  simp [Denumerable.decode_eq_ofNat]

/-- Whether `p` and `p'` are comparable under prefix order. -/
private def isPrefixCmp (p p' : Bits) : Bool :=
  (if List.take p'.length p = p' then true else false) ||
  (if List.take p.length p' = p then true else false)

private lemma isPrefixCmp_eq_true_iff (p p' : Bits) :
    isPrefixCmp p p' = true ↔ p' <+: p ∨ p <+: p' := by
  unfold isPrefixCmp
  rw [Bool.or_eq_true, isPrefix_iff_take p' p, isPrefix_iff_take p p']
  by_cases h1 : List.take p'.length p = p' <;> by_cases h2 : List.take p.length p' = p <;>
    simp [h1, h2]

private lemma primrec_isPrefixCmp : Primrec₂ isPrefixCmp := by
  change Primrec (fun x : Bits × Bits =>
    (if List.take x.2.length x.1 = x.2 then true else false) ||
    (if List.take x.1.length x.2 = x.1 then true else false))
  refine Primrec.or.comp ?_ ?_
  · exact Primrec.ite
      (Primrec.eq.comp
        (Primrec.list_take.comp (Primrec.list_length.comp Primrec.snd) Primrec.fst)
        Primrec.snd)
      (Primrec.const true) (Primrec.const false)
  · exact Primrec.ite
      (Primrec.eq.comp
        (Primrec.list_take.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd)
        Primrec.fst)
      (Primrec.const true) (Primrec.const false)

/-- Whether `c` halts at step `t` on input `n` with a valid `Bits` output. -/
private def evalBits (c : Nat.Partrec.Code) (t n : ℕ) : Option Bits :=
  (c.evaln t n).bind (Encodable.decode (α := Bits))

private lemma primrec_evalBits :
    Primrec (fun a : (Nat.Partrec.Code × ℕ) × ℕ => evalBits a.1.1 a.1.2 a.2) := by
  refine Primrec.option_bind
    (f := fun a : (Nat.Partrec.Code × ℕ) × ℕ => a.1.1.evaln a.1.2 a.2)
    (Nat.Partrec.Code.primrec_evaln.comp
      (Primrec.pair
        (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst))
        Primrec.snd))
    (Primrec.to₂ ((Primrec.decode (α := Bits)).comp
      (@Primrec.snd ((Nat.Partrec.Code × ℕ) × ℕ) ℕ _ _)))

/-- Check whether `n'` canonically decodes to a prefix-comparable input `p'`. -/
private def matchComparable (p : Bits) (n' : ℕ) : Bool :=
  @Option.casesOn Bits (fun _ => Bool) (Encodable.decode (α := Bits) n') false fun p' =>
    (if Encodable.encode p' = n' then true else false) && isPrefixCmp p p'

private lemma primrec_matchComparable : Primrec₂ matchComparable := by
  change Primrec (fun x : Bits × ℕ => matchComparable x.1 x.2)
  refine Primrec.option_casesOn
    (o := fun x : Bits × ℕ => Encodable.decode (α := Bits) x.2)
    ((Primrec.decode (α := Bits)).comp Primrec.snd)
    (Primrec.const false) ?_
  change Primrec (fun x : (Bits × ℕ) × Bits =>
    (if Encodable.encode x.2 = x.1.2 then true else false) && isPrefixCmp x.1.1 x.2)
  refine Primrec.and.comp ?_ ?_
  · exact Primrec.ite
      (Primrec.eq.comp (Primrec.encode.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
      (Primrec.const true) (Primrec.const false)
  · exact primrec_isPrefixCmp.comp (Primrec.fst.comp Primrec.fst) Primrec.snd

/-- Check whether step `s'` produces a halting valid-bits computation of `c` on a prefix-comparable
input `p'`. -/
private def hasConflictAt (c : Nat.Partrec.Code) (p : Bits) (s' : ℕ) : Bool :=
  matchComparable p (Nat.unpair s').2 &&
  (evalBits c (Nat.unpair s').1 (Nat.unpair s').2).isSome

private lemma primrec_hasConflictAt :
    Primrec (fun a : (Nat.Partrec.Code × Bits) × ℕ => hasConflictAt a.1.1 a.1.2 a.2) := by
  refine Primrec.and.comp ?_ ?_
  · exact primrec_matchComparable.comp
      (Primrec.snd.comp Primrec.fst)
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
  · exact Primrec.option_isSome.comp
      (primrec_evalBits.comp
        (Primrec.pair
          (Primrec.pair
            (Primrec.fst.comp Primrec.fst)
            (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
          (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))))

private def hasEarlierConflict (c : Nat.Partrec.Code) (p : Bits) (s : ℕ) : Bool :=
  @Nat.rec (fun _ => Bool) false (fun s' ih => ih || hasConflictAt c p s') s

private lemma hasEarlierConflict_eq_true_iff (c : Nat.Partrec.Code) (p : Bits) (s : ℕ) :
    hasEarlierConflict c p s = true ↔ ∃ s' < s, hasConflictAt c p s' = true := by
  induction s with
  | zero => simp [hasEarlierConflict]
  | succ s ih =>
    change (hasEarlierConflict c p s || hasConflictAt c p s) = true ↔ _
    rw [Bool.or_eq_true, ih]
    constructor
    · rintro (⟨s', hs', h⟩ | h)
      · exact ⟨s', by omega, h⟩
      · exact ⟨s, Nat.lt_succ_self s, h⟩
    · rintro ⟨s', hs', h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs' with hlt | rfl
      · exact Or.inl ⟨s', hlt, h⟩
      · exact Or.inr h

private lemma primrec_hasEarlierConflict :
    Primrec (fun a : (Nat.Partrec.Code × Bits) × ℕ => hasEarlierConflict a.1.1 a.1.2 a.2) := by
  have hstep : Primrec (fun x : (Nat.Partrec.Code × Bits) × (ℕ × Bool) =>
      x.2.2 || hasConflictAt x.1.1 x.1.2 x.2.1) :=
    Primrec.or.comp (Primrec.snd.comp Primrec.snd)
      (primrec_hasConflictAt.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)))
  exact Primrec.nat_rec
    (f := fun _ : Nat.Partrec.Code × Bits => false)
    (g := fun (cp : Nat.Partrec.Code × Bits) (sih : ℕ × Bool) =>
      sih.2 || hasConflictAt cp.1 cp.2 sih.1)
    (Primrec.const false) hstep

/-- Filtered simulation of code `c` on input `p` at step `t`. -/
private def evalFiltered (c : Nat.Partrec.Code) (p : Bits) (t : ℕ) : Option Bits :=
  bif hasEarlierConflict c p (Nat.pair t (Encodable.encode p)) then none
  else evalBits c t (Encodable.encode p)

private lemma primrec_evalFiltered :
    Primrec (fun a : (Nat.Partrec.Code × Bits) × ℕ => evalFiltered a.1.1 a.1.2 a.2) := by
  refine Primrec.cond ?_ (Primrec.const (none : Option Bits)) ?_
  · exact primrec_hasEarlierConflict.comp
      (Primrec.pair Primrec.fst
        (primrec_nat_pair.comp Primrec.snd (Primrec.encode.comp (Primrec.snd.comp Primrec.fst))))
  · exact primrec_evalBits.comp
      (Primrec.pair
        (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (Primrec.encode.comp (Primrec.snd.comp Primrec.fst)))

/-- Single-step filtered universal simulation. -/
private def univStep (u : Bits) (t : ℕ) : Option Bits :=
  (parseHeader u).bind fun ep =>
    evalFiltered (Denumerable.ofNat Nat.Partrec.Code ep.1) ep.2 t

private lemma primrec_univStep : Primrec₂ univStep := by
  change Primrec (fun x : Bits × ℕ => univStep x.1 x.2)
  refine Primrec.option_bind
    (f := fun ut : Bits × ℕ => parseHeader ut.1)
    (primrec_parseHeader.comp Primrec.fst) ?_
  change Primrec (fun x : (Bits × ℕ) × (ℕ × Bits) =>
    evalFiltered (Denumerable.ofNat Nat.Partrec.Code x.2.1) x.2.2 x.1.2)
  exact primrec_evalFiltered.comp
    (Primrec.pair
      (Primrec.pair
        (primrec_ofNat_code.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.fst))

/-- The universal prefix-free decoder. -/
private def U : Decoder := fun u => Nat.rfindOpt (univStep u)

private lemma mem_rfindOpt_iff {α : Type*} {f : ℕ → Option α} {x : α} :
    x ∈ Nat.rfindOpt f ↔ ∃ t, f t = some x ∧ ∀ t' < t, f t' = none := by
  let p : ℕ →. Bool := fun n => Part.some (f n).isSome
  change x ∈ (Nat.rfind p).bind (fun n => Part.ofOption (f n)) ↔ _
  rw [Part.mem_bind_iff]
  constructor
  · rintro ⟨t, ht, hx⟩
    rw [Part.mem_ofOption] at hx
    rw [Nat.mem_rfind] at ht
    refine ⟨t, hx, fun m hm => ?_⟩
    have hfalse : false ∈ p m := ht.2 hm
    rw [Part.mem_some_iff] at hfalse
    cases hfm : f m with
    | none => rfl
    | some _ => simp [hfm] at hfalse
  · rintro ⟨t, hx, hlt⟩
    refine ⟨t, ?_, Part.mem_ofOption.mpr hx⟩
    rw [Nat.mem_rfind]
    refine ⟨by change true ∈ Part.some (f t).isSome; rw [Part.mem_some_iff]; simp [hx], fun {m} hm => ?_⟩
    change false ∈ Part.some (f m).isSome
    rw [Part.mem_some_iff]
    simp [hlt m hm]

private lemma univStep_some_spec {u out : Bits} {t : ℕ} (h : univStep u t = some out) :
    ∃ e p,
      parseHeader u = some (e, p) ∧
      evalBits (Denumerable.ofNat Nat.Partrec.Code e) t (Encodable.encode p) = some out ∧
      hasEarlierConflict (Denumerable.ofNat Nat.Partrec.Code e) p
        (Nat.pair t (Encodable.encode p)) = false := by
  unfold univStep at h
  cases hp : parseHeader u with
  | none => simp [hp] at h
  | some ep =>
    rcases ep with ⟨e, p⟩
    simp only [hp, Option.bind_some, evalFiltered] at h
    set c := Denumerable.ofNat Nat.Partrec.Code e
    cases hconf : hasEarlierConflict c p (Nat.pair t (Encodable.encode p)) with
    | true => simp [hconf] at h
    | false =>
      simp only [hconf, cond_false] at h
      exact ⟨e, p, rfl, h, hconf⟩

private lemma hasConflictAt_of_evalBits {c : Nat.Partrec.Code} {p p' out' : Bits} {t' : ℕ}
    (hcmp : p' <+: p ∨ p <+: p')
    (hev : evalBits c t' (Encodable.encode p') = some out') :
    hasConflictAt c p (Nat.pair t' (Encodable.encode p')) = true := by
  unfold hasConflictAt matchComparable
  rw [Nat.unpair_pair, Encodable.encodek, hev]
  simp only [↓reduceIte, Bool.true_and, Option.isSome_some, Bool.and_true]
  exact (isPrefixCmp_eq_true_iff p p').mpr hcmp

private lemma prefixMachine_U : PrefixMachine U := by
  refine ⟨Partrec.rfindOpt primrec_univStep.to_comp, ?_⟩
  intro u v huv hu hv
  obtain ⟨out₁, hmem₁⟩ := Part.dom_iff_mem.mp hu
  obtain ⟨out₂, hmem₂⟩ := Part.dom_iff_mem.mp hv
  obtain ⟨t₁, hstep₁, _⟩ := mem_rfindOpt_iff.mp hmem₁
  obtain ⟨t₂, hstep₂, _⟩ := mem_rfindOpt_iff.mp hmem₂
  obtain ⟨e₁, p₁, hph₁, hev₁, hconf₁⟩ := univStep_some_spec hstep₁
  obtain ⟨e₂, p₂, hph₂, hev₂, hconf₂⟩ := univStep_some_spec hstep₂
  obtain ⟨heq, hp⟩ := parseHeader_prefix hph₁ hph₂ huv
  subst heq
  set c := Denumerable.ofNat Nat.Partrec.Code e₁
  by_contra hne
  have hpne : p₁ ≠ p₂ := fun h => hne (parseHeader_eq_of_eq hph₁ (h ▸ hph₂))
  have hsne : Nat.pair t₁ (Encodable.encode p₁) ≠ Nat.pair t₂ (Encodable.encode p₂) := by
    intro hpair
    have h2 := congrArg (fun n => (Nat.unpair n).2) hpair
    rw [Nat.unpair_pair, Nat.unpair_pair] at h2
    exact hpne (Encodable.encode_injective h2)
  rcases lt_or_gt_of_ne hsne with hlt | hgt
  · have htrue : hasEarlierConflict c p₂ (Nat.pair t₂ (Encodable.encode p₂)) = true :=
      (hasEarlierConflict_eq_true_iff _ _ _).mpr
        ⟨Nat.pair t₁ (Encodable.encode p₁), hlt,
          hasConflictAt_of_evalBits (Or.inl hp) hev₁⟩
    rw [htrue] at hconf₂
    cases hconf₂
  · have htrue : hasEarlierConflict c p₁ (Nat.pair t₁ (Encodable.encode p₁)) = true :=
      (hasEarlierConflict_eq_true_iff _ _ _).mpr
        ⟨Nat.pair t₂ (Encodable.encode p₂), hgt,
          hasConflictAt_of_evalBits (Or.inr hp) hev₂⟩
    rw [htrue] at hconf₁
    cases hconf₁

private lemma simulates_U {M : Decoder} (hM : PrefixMachine M) :
    ∃ c : ℕ, ∀ s p : Bits, s ∈ M p → ∃ q, s ∈ U q ∧ q.length ≤ p.length + c := by
  obtain ⟨hpart, hpf⟩ := hM
  obtain ⟨code, hcode⟩ := Nat.Partrec.Code.exists_code.mp hpart
  set e := Encodable.encode code
  have hofNat : Denumerable.ofNat Nat.Partrec.Code e = code := Denumerable.ofNat_encode code
  refine ⟨e + 1, ?_⟩
  intro s p hs
  refine ⟨List.replicate e true ++ false :: p, ?_, ?_⟩
  · have heval : Encodable.encode s ∈ code.eval (Encodable.encode p) := by
      rw [hcode]
      simp only [Part.mem_bind_iff, Part.mem_ofOption, Encodable.encodek, Part.mem_map_iff]
      exact ⟨p, rfl, s, hs, rfl⟩
    have hex : ∃ t, (code.evaln t (Encodable.encode p)).isSome := by
      obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp heval
      exact ⟨t, by simp [Option.mem_def.mp ht]⟩
    classical
    set t₀ := Nat.find hex
    have ht₀_isSome : (code.evaln t₀ (Encodable.encode p)).isSome := Nat.find_spec hex
    obtain ⟨y₀, hy₀⟩ := Option.isSome_iff_exists.mp ht₀_isSome
    have hy₀_eval : y₀ ∈ code.eval (Encodable.encode p) :=
      Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr hy₀)
    have hy₀_eq : y₀ = Encodable.encode s := Part.mem_unique hy₀_eval heval
    have hno_conf : hasEarlierConflict code p (Nat.pair t₀ (Encodable.encode p)) = false := by
      cases hcf : hasEarlierConflict code p (Nat.pair t₀ (Encodable.encode p)) with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨s', hs'lt, hcat⟩ := (hasEarlierConflict_eq_true_iff _ _ _).mp hcf
        unfold hasConflictAt at hcat
        rw [Bool.and_eq_true] at hcat
        obtain ⟨hmatch, hev'_bits⟩ := hcat
        generalize ht' : (Nat.unpair s').1 = t' at hev'_bits
        generalize hn' : (Nat.unpair s').2 = n' at hmatch hev'_bits
        unfold matchComparable at hmatch
        cases hdec_p' : Encodable.decode (α := Bits) n' with
        | none => simp [hdec_p'] at hmatch
        | some p' =>
          simp only [hdec_p', Bool.and_eq_true] at hmatch
          obtain ⟨henc_b, hcmp_b⟩ := hmatch
          have henc : Encodable.encode p' = n' := by
            by_cases h : Encodable.encode p' = n'
            · exact h
            · simp [h] at henc_b
          have hcmp : p' <+: p ∨ p <+: p' := (isPrefixCmp_eq_true_iff p p').mp hcmp_b
          unfold evalBits at hev'_bits
          cases hev' : code.evaln t' n' with
          | none => simp [hev'] at hev'_bits
          | some y' =>
            have hy'_eval : y' ∈ code.eval n' :=
              Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr hev')
            rw [hcode] at hy'_eval
            simp only [Part.mem_bind_iff, Part.mem_ofOption, hdec_p', Part.mem_map_iff] at hy'_eval
            obtain ⟨p'', hp'', s'', hs'', _⟩ := hy'_eval
            have hp''eq : p' = p'' := Option.some.inj hp''
            have hdom_p' : (M p').Dom := Part.dom_iff_mem.mpr ⟨s'', hp''eq ▸ hs''⟩
            have hdom_p : (M p).Dom := Part.dom_iff_mem.mpr ⟨s, hs⟩
            have hp'_eq : p' = p := by
              rcases hcmp with h1 | h2
              · exact hpf p' p h1 hdom_p' hdom_p
              · exact (hpf p p' h2 hdom_p hdom_p').symm
            have ht'_lt : t' < t₀ := by
              by_contra hge
              have hle : t₀ ≤ t' := Nat.le_of_not_lt hge
              have hs'_eq : s' = Nat.pair t' (Encodable.encode p) := by
                rw [← hp'_eq, henc, ← ht', ← hn']
                exact (Nat.pair_unpair s').symm
              rw [hs'_eq] at hs'lt
              rcases lt_or_eq_of_le hle with hlt' | rfl
              · exact lt_asymm hs'lt (Nat.pair_lt_pair_left (Encodable.encode p) hlt')
              · exact lt_irrefl _ hs'lt
            have hmin := Nat.find_min hex ht'_lt
            rw [← henc, hp'_eq] at hev'
            simp [hev'] at hmin
    unfold U
    rw [mem_rfindOpt_iff]
    refine ⟨t₀, ?_, ?_⟩
    · simp only [univStep, parseHeader_encode, hofNat, Option.bind_some, evalFiltered,
        hno_conf, cond_false, evalBits, hy₀, hy₀_eq, Encodable.encodek]
    · intro t' ht'
      have hnone : code.evaln t' (Encodable.encode p) = none := by
        have hnot := Nat.find_min hex ht'
        cases hev' : code.evaln t' (Encodable.encode p) with
        | none => rfl
        | some _ => simp [hev'] at hnot
      simp only [univStep, parseHeader_encode, hofNat, Option.bind_some, evalFiltered,
        evalBits, hnone, Option.bind_none, Bool.cond_self]
  · simp [List.length_append, List.length_replicate]
    omega

/-- Length-prefixed identity decoder `1^{|s|} 0 s ↦ s` used to witness surjectivity of `U`. -/
private def idDecoderOpt (u : Bits) : Option Bits :=
  (parseHeader u).bind fun ep => if ep.2.length = ep.1 then some ep.2 else none

private def idDecoder : Decoder := fun u => Part.ofOption (idDecoderOpt u)

private lemma prefixMachine_idDecoder : PrefixMachine idDecoder := by
  refine ⟨?_, ?_⟩
  · have hprim : Primrec idDecoderOpt := by
      refine Primrec.option_bind (f := parseHeader) primrec_parseHeader ?_
      change Primrec (fun x : Bits × (ℕ × Bits) =>
        if x.2.2.length = x.2.1 then some x.2.2 else none)
      exact Primrec.ite
        (Primrec.eq.comp
          (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.fst.comp Primrec.snd))
        (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.const (none : Option Bits))
    exact Computable.ofOption hprim.to_comp
  · intro u v huv hu hv
    obtain ⟨s₁, hs₁⟩ := Part.dom_iff_mem.mp hu
    obtain ⟨s₂, hs₂⟩ := Part.dom_iff_mem.mp hv
    simp only [idDecoder, Part.mem_ofOption, idDecoderOpt] at hs₁ hs₂
    cases h1 : parseHeader u with
    | none => simp [h1] at hs₁
    | some ep₁ =>
      rcases ep₁ with ⟨k₁, p₁⟩
      simp only [h1, Option.bind_some] at hs₁
      by_cases hl₁ : p₁.length = k₁
      · simp only [hl₁, ↓reduceIte] at hs₁
        cases h2 : parseHeader v with
        | none => simp [h2] at hs₂
        | some ep₂ =>
          rcases ep₂ with ⟨k₂, p₂⟩
          simp only [h2, Option.bind_some] at hs₂
          by_cases hl₂ : p₂.length = k₂
          · simp only [hl₂, ↓reduceIte] at hs₂
            obtain ⟨hk, hp⟩ := parseHeader_prefix h1 h2 huv
            rcases hp with ⟨r, hr⟩
            have hrnil : r = [] := by
              have hlen := congrArg List.length hr
              simp only [List.length_append] at hlen
              exact List.eq_nil_of_length_eq_zero (by omega)
            rw [hrnil, List.append_nil] at hr
            subst hk; subst hr
            exact parseHeader_eq_of_eq h1 h2
          · simp [hl₂] at hs₂
      · simp [hl₁] at hs₁

private lemma surjective_U : ∀ s : Bits, ∃ p, s ∈ U p := by
  obtain ⟨c, hsim⟩ := simulates_U prefixMachine_idDecoder
  intro s
  have hmem : s ∈ idDecoder (List.replicate s.length true ++ false :: s) := by
    simp [idDecoder, idDecoderOpt, parseHeader_encode]
  obtain ⟨q, hq, _⟩ := hsim s _ hmem
  exact ⟨q, hq⟩

end MinimalKDegreeR1H1

open OMA.S_minimal_k_degree MinimalKDegreeR1H1 in
theorem OMA.solution : OMA.R_minimal_k_degree_R1.H1 :=
  ⟨U, prefixMachine_U, surjective_U, fun _ hM => simulates_U hM⟩
