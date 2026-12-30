import OMAReductions.R_oeis_a303462_R1_H2_R5
import Mathlib

-- Step oeis-a303462.R1.H2.R5.H1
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

private lemma digitStr_eq_tape_terms (k : ℕ) :
    digitStr (fun i => a (i + 1)) k = tape (terms k) := by
  rw [str_eq]
  congr 1
  have hlen : (terms k).length = k := terms_length k
  conv_lhs => rw [← hlen]
  apply fixed_seg
  intro i hi
  have hi' : i < k := by omega
  have eq := terms_getD_eq_a (n := i + 1) (N := k) (by omega) hi'
  rw [Nat.add_sub_cancel] at eq
  exact eq.symm

private lemma tape_terms_ge_index (k : ℕ) : k ≤ (tape (terms k)).length := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hsucc : terms (k + 1) = terms k ++ [a (k + 1)] := by
      rw [terms, ← unroll]
    have hpos : 0 < (word (a (k + 1))).length := headsize (step k).1.1
    rw [hsucc, tape_add, tape_single, List.length_append]
    omega

private lemma a_succ_inj : Function.Injective (fun i : ℕ => a (i + 1)) := by
  intro i j hij
  dsimp only at hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : a (i + 1) ∈ terms j := by
      rw [List.mem_iff_getElem]
      have hi : i < (terms j).length := by rw [terms_length]; exact hlt
      refine ⟨i, hi, ?_⟩
      have eq := terms_getD_eq_a (n := i + 1) (N := j) (by omega) hlt
      rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi] at eq
      exact eq
    rw [hij] at hmem
    exact (step j).1.2.1 hmem
  · have hmem : a (j + 1) ∈ terms i := by
      rw [List.mem_iff_getElem]
      have hj : j < (terms i).length := by rw [terms_length]; exact hgt
      refine ⟨j, hj, ?_⟩
      have eq := terms_getD_eq_a (n := j + 1) (N := i) (by omega) hgt
      rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hj] at eq
      exact eq
    rw [← hij] at hmem
    exact (step i).1.2.1 hmem

private lemma eventually_gt (M : ℕ) : ∃ K : ℕ, ∀ k ≥ K, M < a (k + 1) := by
  classical
  let S := (Finset.Icc 1 M).filter fun x => ∃ i : ℕ, a (i + 1) = x
  let idx : ℕ → ℕ := fun x => if h : ∃ i : ℕ, a (i + 1) = x then h.choose else 0
  refine ⟨S.sup (fun x => idx x + 1) + 1, fun k hk => ?_⟩
  by_contra hle
  have hmem : a (k + 1) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(step k).1.1, by omega⟩, ⟨k, rfl⟩⟩
  have hspec : a (idx (a (k + 1)) + 1) = a (k + 1) := by
    have hex : ∃ i : ℕ, a (i + 1) = a (k + 1) := ⟨k, rfl⟩
    dsimp [idx]; rw [dif_pos hex]; exact hex.choose_spec
  have heq : idx (a (k + 1)) = k := a_succ_inj hspec
  have hsup : idx (a (k + 1)) + 1 ≤ S.sup (fun x => idx x + 1) :=
    Finset.le_sup (f := fun x => idx x + 1) hmem
  omega

private lemma selfSimilar_of_prefix {u v : List ℕ} (hpre : u <+: v) (hv : SelfSimilar v) :
    SelfSimilar u := by
  obtain ⟨w, rfl⟩ := hpre
  intro i hi
  have h := hv i (by rw [List.length_append]; omega)
  rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ (by omega)] at h
  exact h

private lemma word_mul_ten_add_one (m : ℕ) (hm : 1 ≤ m) :
    word (10 * m + 1) = word m ++ [1] := by
  have h1 : Nat.digits 10 (10 * m + 1) = 1 :: Nat.digits 10 m := by
    rw [Nat.digits_def' (by decide) (by omega)]
    simp [show (10 * m + 1) % 10 = 1 by omega, show (10 * m + 1) / 10 = m by omega]
  unfold word
  rw [h1, List.reverse_cons]

end

theorem OMA.solution : OMA.R_oeis_a303462_R1_H2_R5.H1 := by
  constructor
  · intro m r hm hr hlen
    obtain ⟨K₁, hK₁⟩ := eventually_gt m
    refine ⟨max K₁ (2 * r + 1), fun k hk hodd hmatch => ?_⟩
    rw [digitStr_eq_tape_terms k] at hodd hmatch
    let s := tape (terms k)
    have hodd_s : s.length % 2 = 1 := hodd
    have hs_ge : 2 * r + 1 ≤ s.length :=
      le_trans (le_max_right _ _) (le_trans hk (tape_terms_ge_index k))
    have hm_wlen : (word m).length = 2 * r := by unfold word; rw [List.length_reverse]; exact hlen
    have hm_lt : m < a (k + 1) := hK₁ k (le_trans (le_max_left _ _) hk)
    let u := s.length / 2
    have h2u : s.length = 2 * u + 1 := by dsimp [u]; omega
    have hss_s : SelfSimilar s := (good k).1.2.2
    have hss : SelfSimilar (s ++ word m) := by
      intro i hi
      rw [List.length_append, hm_wlen] at hi
      by_cases hlt : 2 * i < s.length
      · rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ (by omega)]
        exact hss_s i hlt
      · have hi_ge : u + 1 ≤ i := by omega
        have hi_lt : i < u + 1 + r := by omega
        let j : Fin r := ⟨i - (u + 1), by omega⟩
        have h2i_ge : s.length ≤ 2 * i := by omega
        have h2i_sub : 2 * i - s.length = 2 * j.val + 1 := by dsimp [j]; omega
        have hi_in_s : i < s.length := by omega
        rw [List.getD_append_right _ _ _ _ h2i_ge, h2i_sub, List.getD_append _ _ _ _ hi_in_s]
        have hm_eq : s.getD (u + 1 + j.val) 0 = (word m).getD (2 * j.val + 1) 0 := hmatch j
        have hidx : u + 1 + j.val = i := by dsimp [j]; omega
        rw [← hm_eq, hidx]
    have hnext : next (s ++ word m) ≠ 0 := by
      unfold next
      have hodd_len : (s ++ word m).length % 2 = 1 := by
        rw [List.length_append, hm_wlen]; omega
      rw [if_neg (by omega)]; decide
    have hmem : m ∈ terms k := earlier hm ⟨hss, hnext⟩ hm_lt
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hmem
    have hi_lt : i < k := by rwa [terms_length] at hi
    have ha_eq : a (i + 1) = m := by
      have eq := terms_getD_eq_a (n := i + 1) (N := k) (by omega) hi_lt
      rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi, he] at eq
      exact eq.symm
    exact ⟨i, hi_lt, ha_eq⟩
  · intro m k hm hak
    have hlt : m < a (k + 1) := by omega
    have hstep_ss : SelfSimilar (tape (terms k) ++ word (a (k + 1))) := (step k).1.2.2.1
    have hwa : word (a (k + 1)) = word m ++ [1] := by rw [hak, word_mul_ten_add_one m hm]
    have hss : SelfSimilar (tape (terms k) ++ word m) := by
      rw [hwa, ← List.append_assoc] at hstep_ss
      exact selfSimilar_of_prefix (List.prefix_append _ _) hstep_ss
    have hnext : next (tape (terms k) ++ word m) ≠ 0 := by
      unfold next
      by_cases hev : 0 < (tape (terms k) ++ word m).length ∧ (tape (terms k) ++ word m).length % 2 = 0
      · rw [if_pos hev]
        let u := (tape (terms k) ++ word m).length / 2
        have hlen_app : (tape (terms k) ++ word m).length = (tape (terms k)).length + (word m).length :=
          List.length_append
        have h2u : 2 * u = (tape (terms k)).length + (word m).length := by omega
        have h2u_lt : 2 * u < (tape (terms k) ++ word (a (k + 1))).length := by
          rw [hwa, List.length_append, List.length_append, List.length_singleton]; omega
        have hss_u := hstep_ss u h2u_lt
        have hleft : (tape (terms k) ++ word (a (k + 1))).getD (2 * u) 0 = 1 := by
          rw [hwa, ← List.append_assoc, List.getD_append_right _ _ _ _ (by rw [hlen_app]; omega)]
          have hsub : 2 * u - (tape (terms k) ++ word m).length = 0 := by rw [hlen_app]; omega
          rw [hsub]; rfl
        have hu_lt : u < (tape (terms k) ++ word m).length := by omega
        have hright : (tape (terms k) ++ word (a (k + 1))).getD u 0 =
            (tape (terms k) ++ word m).getD u 0 := by
          rw [hwa, ← List.append_assoc, List.getD_append _ _ _ _ hu_lt]
        rw [hleft, hright] at hss_u
        rw [← hss_u]; decide
      · rw [if_neg hev]; decide
    have hmem : m ∈ terms k := earlier hm ⟨hss, hnext⟩ hlt
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hmem
    have hi_lt : i < k := by rwa [terms_length] at hi
    have ha_eq : a (i + 1) = m := by
      have eq := terms_getD_eq_a (n := i + 1) (N := k) (by omega) hi_lt
      rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi, he] at eq
      exact eq.symm
    exact ⟨i + 1, by omega, ha_eq⟩
