import OMAReductions.R_oeis_a303462_R1_H2_R2_H2_R1_H3_R1
import Mathlib

-- Step oeis-a303462.R1.H2.R2.H2.R1.H3.R1.H1
-- Credit: @Magicalliuning (Liuning Peng), with Gemini 4 Neon
-- Source: https://oeis.org/A303462
-- Parent board https://lefttosolve.com/api/desk/board?problem=oeis-a303462&since=2662933
-- The eligibility, word, and greedy-step lemmas (`Fits`, `ext_iff`, `earlier`) adapt @Ho2ru's notes.
-- uses note #2662934
-- uses note #2662943
-- uses note #2662947
-- uses note #2662958

open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1

section

private def word (m : ℕ) := (Nat.digits 10 m).reverse
private def tape (l : List ℕ) := (l.map word).flatten
private def next (s : List ℕ) :=
  if 0 < s.length ∧ s.length % 2 = 0 then s.getD (s.length / 2) 0 else 1
private def Basic (l : List ℕ) := l.Nodup ∧ (∀ m ∈ l, 0 < m) ∧ SelfSimilar (tape l)
private def Good (l : List ℕ) := Basic l ∧ next (tape l) ≠ 0
private def Fits (s : List ℕ) (m : ℕ) : Prop :=
  SelfSimilar (s ++ word m) ∧ next (s ++ word m) ≠ 0
private def Fresh (l : List ℕ) (m : ℕ) : Prop := 0 < m ∧ m ∉ l ∧ Fits (tape l) m

private lemma tape_add (l r : List ℕ) : tape (l ++ r) = tape l ++ tape r := by simp [tape]
private lemma tape_single (m : ℕ) : tape [m] = word m := by simp [tape]

private lemma tape_mem {l : List ℕ} {x : ℕ} (h : x ∈ tape l) : x < 10 := by
  obtain ⟨u, hu, hx⟩ := List.mem_flatten.mp h
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp hu
  exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp hx)

private lemma size {l : List ℕ} {m : ℕ} (h : m ∈ l) : (word m).length ≤ (tape l).length := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem h
  simp [tape]; omega

private lemma lead {n : ℕ} (h : 0 < n) : (word n).getD 0 0 ≠ 0 := by
  have he : (Nat.digits 10 n) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr h.ne'
  have hne : word n ≠ [] := by simpa [word] using he
  rw [List.getD_eq_getElem _ _ (List.length_pos_iff.mpr hne)]
  simpa [word, List.getElem_reverse, List.getLast_eq_getElem] using Nat.getLast_digit_ne_zero 10 h.ne'

private lemma headsize {n : ℕ} (h : 0 < n) : 0 < (word n).length := by
  exact List.length_pos_iff.mpr (by simpa [word] using (Nat.digits_ne_nil_iff_ne_zero (b := 10)).mpr h.ne')

private lemma encode {d : ℕ} {r : List ℕ} (h : d ≠ 0) (hd : ∀ c ∈ d :: r, c < 10) :
    ∃ n, 0 < n ∧ word n = d :: r := by
  let n := Nat.ofDigits 10 (d :: r).reverse
  have he : word n = d :: r := by
    unfold word n
    rw [Nat.digits_ofDigits 10 (by decide) _ (fun x hx => hd x (List.mem_reverse.mp hx))
      (by intro hv; rw [List.getLast_reverse]; exact h), List.reverse_reverse]
  exact ⟨n, Nat.pos_of_ne_zero (fun z => by rw [z] at he; simp [word] at he), he⟩

private lemma next_lt {s : List ℕ} (h : ∀ d ∈ s, d < 10) : next s < 10 := by
  unfold next
  split
  · have hi : s.length / 2 < s.length := by omega
    rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem _)
  · decide

private lemma fill_one {s : List ℕ} (h : SelfSimilar s) : SelfSimilar (s ++ [next s]) := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hl : 2 * i < s.length
  · rw [List.getD_append _ _ _ _ hl, List.getD_append _ _ _ _ (show i < s.length by omega)]
    exact h i hl
  by_cases hz : i = 0
  · simp [hz]
  have e : 2 * i = s.length := by omega
  rw [e, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero,
    List.getD_append _ _ _ _ (show i < s.length by omega)]
  unfold next
  rw [if_pos (by omega), show s.length / 2 = i by omega]

private lemma fill_more (k : ℕ) {s : List ℕ} (h : SelfSimilar s) (d : ∀ x ∈ s, x < 10) :
    ∃ r : List ℕ, r.length = k ∧ (∀ x ∈ r, x < 10) ∧ SelfSimilar (s ++ r) := by
  induction k generalizing s with
  | zero => exact ⟨[], rfl, by simp, by simpa using h⟩
  | succ k ih =>
    have hd := next_lt d
    obtain ⟨r, hl, hr, hs⟩ := ih (fill_one h) (by simpa [or_imp, forall_and] using And.intro d hd)
    exact ⟨next s :: r, by simp [hl], by simpa using And.intro hd hr, by simpa using hs⟩

private lemma grow {l : List ℕ} (h : Good l) : ∃ m, Good (l ++ [m]) := by
  let s := tape l
  have d : ∀ x ∈ s, x < 10 := fun _ hx => tape_mem hx
  have hd := next_lt d
  obtain ⟨r, hl, hr, hs⟩ := fill_more s.length (fill_one h.1.2.2)
    (by change ∀ x ∈ s ++ [next s], x < 10; simpa [or_imp, forall_and] using And.intro d hd)
  obtain ⟨m, hm, hw⟩ := encode (r := r) h.2 (by simpa using And.intro hd hr)
  have H : tape (l ++ [m]) = (s ++ [next s]) ++ r := by simp [hw, s, tape_add, tape_single]
  refine ⟨m, ⟨?_, ?_, by rw [H]; exact hs⟩, ?_⟩
  · refine List.nodup_append.mpr ⟨h.1.1, by simp, ?_⟩
    intro x hx y hy he
    have e : y = m := by simpa using hy
    have hm' : m ∈ l := by rwa [← e, ← he]
    have le := size hm'
    rw [hw, List.length_cons, hl] at le
    exact Nat.not_succ_le_self _ le
  · simpa [or_imp, forall_and] using And.intro h.1.2.1 hm
  · rw [H]
    have hj : ((s ++ [next s]) ++ r).length = 2 * s.length + 1 := by simp [hl]; omega
    rw [next, if_neg (by rw [hj]; omega)]
    decide

private def seg (f : ℕ → ℕ) (n : ℕ) := (List.range n).map f
private lemma seglen (f : ℕ → ℕ) (n : ℕ) : (seg f n).length = n := by simp [seg]

private lemma atSeg (f : ℕ → ℕ) {n i : ℕ} (hi : i < n) : (seg f n).getD i 0 = f i := by
  rw [List.getD_eq_getElem _ _ (show i < (seg f n).length by rw [seglen]; exact hi)]
  simp [seg]

private lemma str_eq (f : ℕ → ℕ) (n : ℕ) : digitStr f n = tape (seg f n) := by
  simp [digitStr, tape, seg, word, Function.comp_def]

private lemma fixed_seg {l : List ℕ} {f : ℕ → ℕ} (h : ∀ i < l.length, f i = l.getD i 0) :
    seg f l.length = l := by
  apply List.ext_getElem (seglen f l.length)
  intro i h1 h2
  rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2, atSeg _ h2, h i h2]

private lemma basic_prefix {u v : List ℕ} (p : u <+: v) (h : Basic v) : Basic u := by
  refine ⟨p.nodup h.1, fun x hx => h.2.1 x (p.subset hx), ?_⟩
  obtain ⟨w, rfl⟩ := p
  intro i hi
  have e := h.2.2 i (by rw [tape_add, List.length_append]; omega)
  rw [tape_add, List.getD_append _ _ _ _ hi,
    List.getD_append _ _ _ _ (show i < (tape u).length by omega)] at e
  exact e

private lemma basic_seg {f : ℕ → ℕ} (h : Valid f) (k : ℕ) : Basic (seg f k) := by
  refine ⟨List.nodup_range.map h.1, ?_, by rw [← str_eq]; exact h.2.2 k⟩
  intro m hm
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
  exact h.2.1 i

private lemma needs {l : List ℕ} (h : Extendable l) : Good l := by
  obtain ⟨f, hf, hl⟩ := h
  have ha := basic_seg hf l.length
  rw [fixed_seg hl] at ha
  refine ⟨ha, ?_⟩
  let n := f l.length
  have hn := hf.2.1 l.length
  have w : SelfSimilar (tape l ++ word n) := by
    have z := (basic_seg hf (l.length + 1)).2.2
    rw [show seg f (l.length + 1) = seg f l.length ++ [n] by simp [seg, List.range_succ, n],
      fixed_seg hl, tape_add, tape_single] at z
    exact z
  unfold next
  split
  · rename_i h'
    have e : 2 * ((tape l).length / 2) = (tape l).length := by omega
    have he := w ((tape l).length / 2) (by
      rw [List.length_append, e]
      exact Nat.lt_add_of_pos_right (headsize hn))
    rw [e, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self,
      List.getD_append _ _ _ _ (show (tape l).length / 2 < (tape l).length by omega)] at he
    exact he ▸ lead hn
  · decide

private noncomputable def growAt (l : {l // Good l}) : {l // Good l} :=
  ⟨l.val ++ [(grow l.property).choose], (grow l.property).choose_spec⟩

private lemma ext_iff (l : List ℕ) : Extendable l ↔ Good l := by
  refine ⟨needs, fun h => ?_⟩
  let L (n : ℕ) := (growAt^[n] ⟨l, h⟩).val
  have st (n : ℕ) : L (n + 1) = L n ++ [(grow (growAt^[n] ⟨l, h⟩).property).choose] := by
    simp only [L, Function.iterate_succ_apply', growAt]
  have lg (n : ℕ) : (L n).length = l.length + n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [st, List.length_append, List.length_singleton, ih, Nat.add_assoc]
  have pre {n m : ℕ} (e : n ≤ m) : L n <+: L m := by
    induction m, e using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ m _ ih => rw [st]; exact ih.trans (List.prefix_append _ _)
  let f (i : ℕ) := (L (i + 1)).getD i 0
  have matchL (i n : ℕ) (hi : i < (L n).length) : f i = (L n).getD i 0 := by
    have mono {x y : ℕ} (hu : i < (L x).length) (xy : x ≤ y) :
        (L x).getD i 0 = (L y).getD i 0 := by
      obtain ⟨w, hw⟩ := pre xy
      rw [← hw, List.getD_append _ _ _ _ hu]
    unfold f
    rcases le_total (i + 1) n with e | e
    · exact mono (by rw [lg]; omega) e
    · exact (mono hi e).symm
  have all (n : ℕ) : Basic (seg f n) := by
    have g : Good (L n) := (growAt^[n] ⟨l, h⟩).property
    apply basic_prefix _ g.1
    conv_rhs => rw [← fixed_seg (f := f) (l := L n) (fun i hi => matchL i n hi)]
    have r : ∀ m, n ≤ m → List.range n <+: List.range m := by
      intro m e
      induction m, e using Nat.le_induction with
      | base => exact List.prefix_rfl
      | succ m _ ih => rw [List.range_succ]; exact ih.trans (List.prefix_append _ _)
    exact (r _ (by rw [lg]; omega)).map f
  refine ⟨f, ⟨?_, ?_, ?_⟩, fun i hi => matchL i 0 hi⟩
  · intro i j e
    let n := i + j + 1
    have hi : i < n := by unfold n; omega
    have hj : j < n := by unfold n; omega
    rw [← atSeg f hi, ← atSeg f hj, List.getD_eq_getElem _ _ (by rw [seglen]; exact hi),
      List.getD_eq_getElem _ _ (by rw [seglen]; exact hj)] at e
    exact (all n).1.getElem_inj_iff.mp e
  · intro i
    exact (all (i + 1)).2.1 _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)
  · intro n
    rw [str_eq]
    exact (all n).2.2

private lemma allowed {l : List ℕ} (h : Good l) (m : ℕ) :
    Extendable (l ++ [m]) ↔ Fresh l m := by
  rw [ext_iff]
  simp only [Good, Basic, List.nodup_append_comm (l₁ := l) (l₂ := [m]), List.singleton_append,
    List.nodup_cons, List.mem_append, List.mem_singleton, tape_add, tape_single,
    h.1.1, Fresh, Fits, and_true]
  constructor
  · rintro ⟨⟨hn, hp, hs⟩, hg⟩
    exact ⟨hp m (.inr rfl), hn, hs, hg⟩
  · rintro ⟨hp, hn, hs, hg⟩
    exact ⟨⟨hn, by rintro x (hx | rfl); exact h.1.2.1 _ hx; exact hp, hs⟩, hg⟩

private lemma good (k : ℕ) : Good (terms k) := by
  induction k with
  | zero =>
    change Good []
    simp [Good, Basic, tape, SelfSimilar, next]
  | succ k ih =>
    obtain ⟨x, hx⟩ := grow ih
    rw [terms]
    exact (ext_iff _).mp (Nat.sInf_mem (s := {m | Extendable (terms k ++ [m])})
      ⟨x, (ext_iff _).mpr hx⟩)

private lemma unroll (k : ℕ) :
    a (k + 1) = sInf {m | Extendable (terms k ++ [m])} := by
  unfold a
  rw [terms, Nat.add_sub_cancel, List.getD_append_right _ _ _ _ (by rw [terms_length])]
  simp [terms_length]

private lemma step (k : ℕ) : IsLeast {m | Fresh (terms k) m} (a (k + 1)) := by
  rw [unroll]
  have e : {m | Fresh (terms k) m} = {m | Extendable (terms k ++ [m])} :=
    Set.ext fun _ => (allowed (good k) _).symm
  rw [e]
  obtain ⟨m, hm⟩ := grow (good k)
  exact ⟨Nat.sInf_mem ⟨m, (ext_iff _).mpr hm⟩, fun _ h => Nat.sInf_le h⟩

private lemma earlier {m k : ℕ} (hp : 0 < m) (hf : Fits (tape (terms k)) m) (h : m < a (k + 1)) :
    m ∈ terms k := by
  by_contra hn
  exact (not_le.mpr h) ((step k).2 (show Fresh _ _ from ⟨hp, hn, hf⟩))

private lemma selfSimilar_of_prefix {u v : List ℕ} (hpre : u <+: v) (hv : SelfSimilar v) :
    SelfSimilar u := by
  obtain ⟨w, rfl⟩ := hpre
  intro i hi
  have h := hv i (by rw [List.length_append]; omega)
  rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ (by omega)] at h
  exact h

private lemma word_len_lt_implies_lt {m x : ℕ} (hm : 1 ≤ m) (hx : 1 ≤ x)
    (hlen : (word m).length < (word x).length) : m < x := by
  have hm_ne : m ≠ 0 := by omega
  have hx_ne : x ≠ 0 := by omega
  have hml : (word m).length = (Nat.digits 10 m).length := by unfold word; rw [List.length_reverse]
  have hxl : (word x).length = (Nat.digits 10 x).length := by unfold word; rw [List.length_reverse]
  have h1 : m < 10 ^ (Nat.digits 10 m).length := Nat.lt_base_pow_length_digits (by decide : 1 < 10)
  have hlog := Nat.length_digits 10 x (by decide) hx_ne
  have h2 : 10 ^ (Nat.digits 10 m).length ≤ 10 ^ Nat.log 10 x :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 10 ^ Nat.log 10 x ≤ x := Nat.pow_log_le_self 10 hx_ne
  omega

private lemma prefix_nonzero_forces_earlier {m c k : ℕ} (hm : 1 ≤ m) (hc : c ≠ 0)
    (hpre : word m ++ [c] <+: word (a (k + 1))) :
    ∃ i < k, a (i + 1) = m := by
  obtain ⟨tail, htail⟩ := hpre
  have hproper : (word m).length < (word (a (k + 1))).length := by
    have := congrArg List.length htail
    simp at this; omega
  have hlt : m < a (k + 1) := word_len_lt_implies_lt hm (step k).1.1 hproper
  have hstep_ss : SelfSimilar (tape (terms k) ++ word (a (k + 1))) := (step k).1.2.2.1
  have hss : SelfSimilar (tape (terms k) ++ word m) :=
    selfSimilar_of_prefix ⟨c :: tail, by rw [← htail, List.append_assoc, List.append_assoc]; simp⟩ hstep_ss
  have hnext : next (tape (terms k) ++ word m) ≠ 0 := by
    unfold next
    by_cases hev : 0 < (tape (terms k) ++ word m).length ∧ (tape (terms k) ++ word m).length % 2 = 0
    · rw [if_pos hev]
      let u := (tape (terms k) ++ word m).length / 2
      have hlen_app : (tape (terms k) ++ word m).length = (tape (terms k)).length + (word m).length :=
        List.length_append
      have h2u : 2 * u = (tape (terms k)).length + (word m).length := by omega
      have h2u_lt : 2 * u < (tape (terms k) ++ word (a (k + 1))).length := by
        rw [List.length_append]; omega
      have hss_u := hstep_ss u h2u_lt
      have hleft : (tape (terms k) ++ word (a (k + 1))).getD (2 * u) 0 = c := by
        rw [List.getD_append_right _ _ _ _ (by omega)]
        have hsub : 2 * u - (tape (terms k)).length = (word m).length := by omega
        rw [hsub, ← htail, List.append_assoc, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
        rfl
      have hu_lt : u < (tape (terms k) ++ word m).length := by omega
      have hright : (tape (terms k) ++ word (a (k + 1))).getD u 0 =
          (tape (terms k) ++ word m).getD u 0 := by
        have hfull : tape (terms k) ++ word (a (k + 1)) =
            (tape (terms k) ++ word m) ++ (c :: tail) := by
          rw [← htail, List.append_assoc, List.append_assoc]; simp
        rw [hfull, List.getD_append _ _ _ _ hu_lt]
      rw [hleft, hright] at hss_u
      rw [← hss_u]; exact hc
    · rw [if_neg hev]; decide
  have hmem : m ∈ terms k := earlier hm ⟨hss, hnext⟩ hlt
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hmem
  have hi_lt : i < k := by rwa [terms_length] at hi
  have ha_eq : a (i + 1) = m := by
    have eq := terms_getD_eq_a (n := i + 1) (N := k) (by omega) hi_lt
    rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi, he] at eq
    exact eq.symm
  exact ⟨i, hi_lt, ha_eq⟩

private lemma digits_append_pow10 (q r t : ℕ) (hq : 1 ≤ q) (hr : r < 10 ^ t) :
    ∃ tail : List ℕ, tail.length = t ∧ word (q * 10 ^ t + r) = word q ++ tail := by
  induction t generalizing r with
  | zero =>
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0; exact ⟨[], rfl, by simp⟩
  | succ t ih =>
    have hr_div : r / 10 < 10 ^ t := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [mul_comm, ← pow_succ']; exact hr)
    obtain ⟨tail, hlen, hw⟩ := ih (r / 10) hr_div
    have hsplit : q * 10 ^ (t + 1) + r = 10 * (q * 10 ^ t + r / 10) + r % 10 := by
      rw [pow_succ]; conv_lhs => rw [← Nat.div_add_mod r 10]
      ring
    have hpos : 0 < q * 10 ^ (t + 1) + r := by have := Nat.one_le_pow (t + 1) 10 (by decide); nlinarith
    have hdig : Nat.digits 10 (q * 10 ^ (t + 1) + r) =
        r % 10 :: Nat.digits 10 (q * 10 ^ t + r / 10) := by
      rw [Nat.digits_def' (by decide) hpos]
      have hm : (q * 10 ^ (t + 1) + r) % 10 = r % 10 := by
        rw [hsplit, Nat.mul_add_mod, Nat.mod_mod]
      have hd : (q * 10 ^ (t + 1) + r) / 10 = q * 10 ^ t + r / 10 := by
        rw [hsplit, Nat.mul_add_div (by decide), Nat.div_eq_of_lt (Nat.mod_lt r (by decide)), add_zero]
      rw [hm, hd]
    refine ⟨tail ++ [r % 10], by rw [List.length_append, List.length_singleton, hlen], ?_⟩
    unfold word at hw ⊢
    rw [hdig, List.reverse_cons, hw, List.append_assoc]

private lemma missing_kills_cone {m c t r : ℕ} (hm : 1 ≤ m) (hc1 : 1 ≤ c) (hc9 : c ≤ 9)
    (hr : r < 10 ^ t) (hmiss : ∀ i : ℕ, 1 ≤ i → a i ≠ m) :
    ∀ i : ℕ, 1 ≤ i → a i ≠ (10 * m + c) * 10 ^ t + r := by
  intro i hi hai
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  obtain ⟨tail, _, hw⟩ := digits_append_pow10 (10 * m + c) r t (by omega) hr
  have hwc : word (10 * m + c) = word m ++ [c] := by
    have hdig : Nat.digits 10 (10 * m + c) = c :: Nat.digits 10 m := by
      rw [Nat.digits_def' (by decide) (by omega)]
      have hmod : (10 * m + c) % 10 = c := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hdiv : (10 * m + c) / 10 = m := by
        rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by omega), add_zero]
      rw [hmod, hdiv]
    unfold word; rw [hdig, List.reverse_cons]
  have hpre : word m ++ [c] <+: word (a (k + 1)) := by
    rw [hai, hw, hwc]; exact ⟨tail, rfl⟩
  obtain ⟨j, _, hj⟩ := prefix_nonzero_forces_earlier hm (by omega) hpre
  exact hmiss (j + 1) (by omega) hj

end

theorem OMA.solution : OMA.R_oeis_a303462_R1_H2_R2_H2_R1_H3_R1.H1 := by
  intro d k hd hk M₁ M₂ hM₁ hM₂
  let S := M₁ ×ˢ (Finset.Icc 1 9 ×ˢ Finset.range (10 ^ (k - 1)))
  let Φ : ℕ × ℕ × ℕ → ℕ := fun p => (10 * p.1 + p.2.1) * 10 ^ (k - 1) + p.2.2
  have hΦ_mem : ∀ p ∈ S, Φ p ∈ M₂ := by
    intro p hp
    obtain ⟨hm, hcr⟩ := Finset.mem_product.mp hp
    obtain ⟨hc, hr⟩ := Finset.mem_product.mp hcr
    obtain ⟨hmlo, hmhi, hmiss⟩ := (hM₁ p.1).mp hm
    obtain ⟨hc1, hc9⟩ := Finset.mem_Icc.mp hc
    have hrlt : p.2.2 < 10 ^ (k - 1) := Finset.mem_range.mp hr
    have hm_pos : 1 ≤ p.1 := le_trans (Nat.one_le_pow _ _ (by decide)) hmlo
    have hlo_shell : 10 ^ (d + k - 1) ≤ Φ p := by
      have h1 : 10 ^ d ≤ 10 * p.1 + p.2.1 := by
        have : 10 ^ d = 10 * 10 ^ (d - 1) := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
        omega
      calc 10 ^ (d + k - 1) = 10 ^ d * 10 ^ (k - 1) := by rw [← pow_add]; congr 1; omega
        _ ≤ (10 * p.1 + p.2.1) * 10 ^ (k - 1) := Nat.mul_le_mul_right _ h1
        _ ≤ Φ p := Nat.le_add_right _ _
    have hhi_shell : Φ p < 10 ^ (d + k) := by
      have h1 : 10 * p.1 + p.2.1 + 1 ≤ 10 * 10 ^ d := by omega
      have h2 : Φ p < (10 * p.1 + p.2.1 + 1) * 10 ^ (k - 1) := by
        dsimp [Φ]
        have hrew : (10 * p.1 + p.2.1 + 1) * 10 ^ (k - 1) =
            (10 * p.1 + p.2.1) * 10 ^ (k - 1) + 10 ^ (k - 1) := by ring
        omega
      calc Φ p < (10 * p.1 + p.2.1 + 1) * 10 ^ (k - 1) := h2
        _ ≤ (10 * 10 ^ d) * 10 ^ (k - 1) := Nat.mul_le_mul_right _ h1
        _ = 10 ^ (d + k) := by rw [← pow_succ', ← pow_add]; congr 1; omega
    exact (hM₂ (Φ p)).mpr ⟨hlo_shell, hhi_shell, missing_kills_cone hm_pos hc1 hc9 hrlt hmiss⟩
  have hΦ_inj : Set.InjOn Φ S := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hr1 : p₁.2.2 < 10 ^ (k - 1) :=
      Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp₁)).2).2
    have hr2 : p₂.2.2 < 10 ^ (k - 1) :=
      Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp₂)).2).2
    have hc1 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp₁)).2).1
    have hc2 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp₂)).2).1
    have hpos : 0 < 10 ^ (k - 1) := by positivity
    have hrem : p₁.2.2 = p₂.2.2 := by
      have h1 := congrArg (· % 10 ^ (k - 1)) heq
      dsimp [Φ] at h1
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at h1
      exact h1
    have hq : 10 * p₁.1 + p₁.2.1 = 10 * p₂.1 + p₂.2.1 := by
      have h1 := congrArg (· / 10 ^ (k - 1)) heq
      dsimp [Φ] at h1
      rw [mul_comm (10 * p₁.1 + p₁.2.1), mul_comm (10 * p₂.1 + p₂.2.1),
        Nat.mul_add_div hpos, Nat.mul_add_div hpos,
        Nat.div_eq_of_lt hr1, Nat.div_eq_of_lt hr2, add_zero, add_zero] at h1
      exact h1
    exact Prod.ext (by omega) (Prod.ext (by omega) hrem)
  have hcard := Finset.card_le_card_of_injOn Φ hΦ_mem hΦ_inj
  dsimp [S] at hcard
  rw [Finset.card_product, Finset.card_product, Nat.card_Icc, Finset.card_range] at hcard
  have h9 : 9 + 1 - 1 = 9 := by decide
  rw [h9] at hcard
  linarith
