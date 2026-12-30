import OMAReductions.R_oeis_a303462_R1_H2_R2_H2_R3
import Mathlib

-- Step oeis-a303462.R1.H2.R2.H2.R3.H2
-- Credit: @Magicalliuning (Liuning Peng), with OpenAI Codex and Gemini 4 Neon
-- Source: https://oeis.org/A303462
-- Parent board https://lefttosolve.com/api/desk/board?problem=oeis-a303462&since=2662933
-- The eligibility, word, and greedy-step lemmas in Erasure adapt @Ho2ru's notes.
-- uses note #2662934
-- uses note #2662943
-- uses note #2662947
-- uses note #2662958
-- uses note #2662963
-- uses note #2663208
-- uses note #2663211
open OMA.S_oeis_a303462
namespace Erasure

def word (m : ℕ) := (Nat.digits 10 m).reverse
def tape (l : List ℕ) := (l.map word).flatten
def next (s : List ℕ) :=
  if 0 < s.length ∧ s.length % 2 = 0 then s.getD (s.length / 2) 0 else 1
def Basic (l : List ℕ) := l.Nodup ∧ (∀ m ∈ l, 0 < m) ∧ SelfSimilar (tape l)
def Good (l : List ℕ) := Basic l ∧ next (tape l) ≠ 0

@[simp] lemma tape_add (l r) : tape (l ++ r) = tape l ++ tape r := by
  simp [tape]

@[simp] lemma tape_single (m) : tape [m] = word m := by simp [tape]
lemma tape_mem {l : List ℕ} {x} (h : x ∈ tape l) : x < 10 := by
  obtain ⟨u,hu,hx⟩ := List.mem_flatten.mp h
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp hu
  exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp hx)

lemma size {l : List ℕ} {m} (h : m ∈ l) : (word m).length ≤ (tape l).length := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem h
  simp [tape]; omega

lemma lead {n : ℕ} (h : 0 < n) : (word n).getD 0 0 ≠ 0 := by
  have he : (Nat.digits 10 n) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr h.ne'
  have hne : word n ≠ [] := by simpa [word] using he
  rw [List.getD_eq_getElem _ _ (List.length_pos_iff.mpr hne)]
  simpa [word, List.getElem_reverse, List.getLast_eq_getElem] using Nat.getLast_digit_ne_zero 10 h.ne'

lemma headsize {n : ℕ} (h : 0 < n) : 0 < (word n).length := by
  exact List.length_pos_iff.mpr (by simpa [word] using (Nat.digits_ne_nil_iff_ne_zero (b:=10)).mpr h.ne')

lemma encode {d : ℕ} {r : List ℕ} (h : d ≠ 0) (hd : ∀ c ∈ d :: r, c < 10) :
    ∃ n, 0 < n ∧ word n = d :: r := by
  let n := Nat.ofDigits 10 (d :: r).reverse
  have he : word n = d :: r := by
    unfold word n
    rw [Nat.digits_ofDigits 10 (by decide) _ (fun x hx => hd x (List.mem_reverse.mp hx))
      (by intro hv; rw [List.getLast_reverse]; exact h),List.reverse_reverse]
  exact ⟨n, Nat.pos_of_ne_zero (fun z => by rw [z] at he; simp [word] at he), he⟩

lemma next_lt {s : List ℕ} (h : ∀ d ∈ s, d < 10) : next s < 10 := by
  unfold next
  split
  · have hi : s.length / 2 < s.length := by omega
    rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem _)
  · decide

lemma fill_one {s : List ℕ} (h : SelfSimilar s) : SelfSimilar (s ++ [next s]) := by
  intro i hi
  simp only [List.length_append,List.length_singleton] at hi
  by_cases hl : 2*i < s.length
  · rw [List.getD_append _ _ _ _ hl,List.getD_append _ _ _ _ (show i < s.length by omega)]
    exact h i hl
  by_cases hz : i = 0
  · simp [hz]
  have e : 2*i = s.length := by omega
  rw [e,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self,List.getD_cons_zero,
    List.getD_append _ _ _ _ (show i < s.length by omega)]
  unfold next
  rw [if_pos (by omega), show s.length / 2 = i by omega]
lemma fill_more (k : ℕ) {s : List ℕ} (h : SelfSimilar s) (d : ∀ x ∈ s, x < 10) :
    ∃ r : List ℕ, r.length = k ∧ (∀ x ∈ r, x < 10) ∧ SelfSimilar (s ++ r) := by
  induction k generalizing s with
  | zero => exact ⟨[],rfl,by simp,by simpa using h⟩
  | succ k ih =>
    have hd := next_lt d
    obtain ⟨r,hl,hr,hs⟩ := ih (fill_one h) (by simpa [or_imp,forall_and] using And.intro d hd)
    exact ⟨next s :: r,by simp [hl],by simpa using And.intro hd hr,by simpa using hs⟩

theorem grow {l : List ℕ} (h : Good l) : ∃ m, Good (l ++ [m]) := by
  let s := tape l
  have d : ∀ x ∈ s, x < 10 := fun _ hx => tape_mem hx
  have hd := next_lt d
  obtain ⟨r,hl,hr,hs⟩ := fill_more s.length (fill_one h.1.2.2)
    (by change ∀ x ∈ s ++ [next s], x < 10; simpa [or_imp,forall_and] using And.intro d hd)
  obtain ⟨m,hm,hw⟩ := encode (r:=r) h.2 (by simpa using And.intro hd hr)
  have H : tape (l ++ [m]) = (s ++ [next s]) ++ r := by simp [hw,s]
  refine ⟨m,⟨?_,?_,by rw [H]; exact hs⟩,?_⟩
  · refine List.nodup_append.mpr ⟨h.1.1, by simp, ?_⟩
    intro a ha b hb he
    have e : b = m := by simpa using hb
    have hm' : m ∈ l := by rwa [← e,← he]
    have le := size hm'
    rw [hw,List.length_cons,hl] at le
    exact Nat.not_succ_le_self _ le
  · simpa [or_imp,forall_and] using And.intro h.1.2.1 hm
  · rw [H]
    have hj : ((s ++ [next s]) ++ r).length = 2*s.length + 1 := by simp [hl]; omega
    rw [next,if_neg (by rw [hj]; omega)]
    decide
end Erasure

-- Limit.lean part A

open OMA.S_oeis_a303462
namespace Erasure

def seg (f : ℕ → ℕ) (n : ℕ) := (List.range n).map f
lemma seglen (f n) : (seg f n).length = n := by simp [seg]
lemma atSeg (f) {n i} (hi : i < n) : (seg f n).getD i 0 = f i := by
  rw [List.getD_eq_getElem _ _ (show i < (seg f n).length by rw [seglen]; exact hi)]
  simp [seg]
lemma str_eq (f n) : digitStr f n = tape (seg f n) := by
  simp [digitStr,tape,seg,word,Function.comp_def]
lemma fixed_seg {l : List ℕ} {f : ℕ → ℕ} (h : ∀ i < l.length, f i = l.getD i 0) :
    seg f l.length = l := by
  apply List.ext_getElem (seglen f l.length)
  intro i h1 h2
  rw [←List.getD_eq_getElem _ 0 h1,←List.getD_eq_getElem _ 0 h2,atSeg _ h2,h i h2]

lemma basic_prefix {u v} (p : u <+: v) (h : Basic v) : Basic u := by
  refine ⟨p.nodup h.1, fun x hx => h.2.1 x (p.subset hx), ?_⟩
  obtain ⟨w,rfl⟩ := p
  intro i hi
  have e := h.2.2 i (by rw [tape_add,List.length_append]; omega)
  rw [tape_add,List.getD_append _ _ _ _ hi,
    List.getD_append _ _ _ _ (show i < (tape u).length by omega)] at e
  exact e

lemma basic_seg {f : ℕ → ℕ} (h : Valid f) (k) : Basic (seg f k) := by
  refine ⟨List.nodup_range.map h.1, ?_,by rw [←str_eq]; exact h.2.2 k⟩
  intro m hm
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
  exact h.2.1 i

lemma needs {l : List ℕ} (h : Extendable l) : Good l := by
  obtain ⟨f,hf,hl⟩ := h
  have a := basic_seg hf l.length
  rw [fixed_seg hl] at a
  refine ⟨a,?_⟩
  let n := f l.length
  have hn := hf.2.1 l.length
  have w : SelfSimilar (tape l ++ word n) := by
    have z := (basic_seg hf (l.length+1)).2.2
    rw [show seg f (l.length+1) = seg f l.length ++ [n] by simp [seg,List.range_succ,n],
      fixed_seg hl,tape_add,tape_single] at z
    exact z
  unfold next
  split
  · rename_i h
    have e : 2*((tape l).length / 2) = (tape l).length := by omega
    have he := w ((tape l).length / 2) (by
      rw [List.length_append,e]
      exact Nat.lt_add_of_pos_right (headsize hn))
    rw [e,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self,
      List.getD_append _ _ _ _ (show (tape l).length/2 < (tape l).length by omega)] at he
    exact he ▸ lead hn
  · decide
noncomputable def growAt (l : {l // Good l}) : {l // Good l} :=
  ⟨l.val ++ [(grow l.property).choose],(grow l.property).choose_spec⟩

theorem ext_iff (l) : Extendable l ↔ Good l := by
  refine ⟨needs,fun h => ?_⟩
  let L (n : ℕ) := (growAt^[n] ⟨l,h⟩).val
  have st (n) : L (n+1) = L n ++ [(grow (growAt^[n] ⟨l,h⟩).property).choose] := by
    simp only [L,Function.iterate_succ_apply',growAt]
  have lg (n) : (L n).length = l.length+n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [st,List.length_append,List.length_singleton,ih,Nat.add_assoc]
  have pre {n m} (e : n ≤ m) : L n <+: L m := by
    induction m,e using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ m _ ih => rw [st];exact ih.trans (List.prefix_append _ _)
  let f i := (L (i+1)).getD i 0
  have matchL (i n) (hi : i < (L n).length) : f i = (L n).getD i 0 := by
    have mono {x y} (hu : i < (L x).length) (xy : x ≤ y) :
        (L x).getD i 0 = (L y).getD i 0 := by
      obtain ⟨w,hw⟩ := pre xy
      rw [←hw,List.getD_append _ _ _ _ hu]
    unfold f
    rcases le_total (i+1) n with e|e
    · exact mono (by rw [lg]; omega) e
    · exact (mono hi e).symm
  have all (n) : Basic (seg f n) := by
    have g : Good (L n) := (growAt^[n] ⟨l,h⟩).property
    apply basic_prefix _ g.1
    conv_rhs => rw [←fixed_seg (f:=f) (l:=L n) (fun i hi => matchL i n hi)]
    have r : ∀ m, n ≤ m → List.range n <+: List.range m := by
      intro m e
      induction m,e using Nat.le_induction with
      | base => exact List.prefix_rfl
      | succ m _ ih => rw [List.range_succ]; exact ih.trans (List.prefix_append _ _)
    exact (r _ (by rw [lg]; omega)).map f
  refine ⟨f,⟨?_,?_,?_⟩, fun i hi => matchL i 0 hi⟩
  · intro i j e
    let n := i+j+1
    have hi : i < n := by unfold n;omega
    have hj : j < n := by unfold n;omega
    rw [←atSeg f hi,←atSeg f hj,List.getD_eq_getElem _ _ (by rw [seglen]; exact hi),
      List.getD_eq_getElem _ _ (by rw [seglen];exact hj)] at e
    exact (all n).1.getElem_inj_iff.mp e
  · intro i
    exact (all (i+1)).2.1 _ (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩)
  · intro n
    rw [str_eq]
    exact (all n).2.2
end Erasure

-- Choice.lean part A

open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1
namespace Erasure

def Fits (s : List ℕ) (m : ℕ) : Prop :=
  SelfSimilar (s ++ word m) ∧ next (s ++ word m) ≠ 0

def Fresh (l : List ℕ) (m : ℕ) : Prop := 0 < m ∧ m ∉ l ∧ Fits (tape l) m

lemma allowed {l : List ℕ} (h : Good l) (m : ℕ) :
    Extendable (l ++ [m]) ↔ Fresh l m := by
  rw [ext_iff]
  simp only [Good,Basic,List.nodup_append_comm (l₁:=l) (l₂:=[m]),List.singleton_append,
    List.nodup_cons,List.mem_append,List.mem_singleton,tape_add,tape_single,
    h.1.1,Fresh,Fits,and_true]
  constructor
  · rintro ⟨⟨hn,hp,hs⟩,hg⟩
    exact ⟨hp m (.inr rfl),hn,hs,hg⟩
  · rintro ⟨hp,hn,hs,hg⟩
    exact ⟨⟨hn,by rintro x (hx|rfl);exact h.1.2.1 _ hx; exact hp,hs⟩,hg⟩

lemma good (k : ℕ) : Good (terms k) := by
  induction k with
  | zero =>
    change Good []
    simp [Good,Basic,tape,SelfSimilar,Erasure.next]
  | succ k ih =>
    obtain ⟨x,hx⟩ := grow ih
    rw [terms]
    exact (ext_iff _).mp (Nat.sInf_mem (s := {m | Extendable (terms k ++ [m])})
      ⟨x,(ext_iff _).mpr hx⟩)

lemma unroll (k : ℕ) :
    a (k+1) = sInf {m | Extendable (terms k ++ [m])} := by
  unfold a
  rw [terms,Nat.add_sub_cancel,List.getD_append_right _ _ _ _ (by rw [terms_length])]
  simp [terms_length]

theorem step (k : ℕ) : IsLeast {m | Fresh (terms k) m} (a (k+1)) := by
  rw [unroll]
  have e : {m | Fresh (terms k) m} = {m | Extendable (terms k ++ [m])} :=
    Set.ext fun _ => (allowed (good k) _).symm
  rw [e]
  have hx := grow (good k)
  obtain ⟨m,hm⟩ := hx
  exact ⟨Nat.sInf_mem ⟨m,(ext_iff _).mpr hm⟩,fun _ h => Nat.sInf_le h⟩
lemma earlier {m k : ℕ} (hp : 0 < m) (hf : Fits (tape (terms k)) m) (h : m < a (k+1)) :
    m ∈ terms k := by
  by_contra hn
  exact (not_le.mpr h) ((step k).2 (show Fresh _ _ from ⟨hp,hn,hf⟩))

lemma longer_tape (k : ℕ) : k ≤ (tape (terms k)).length := by
  induction k with
  | zero => omega
  | succ k ih =>
    have H : terms (k+1) = terms k ++ [a (k+1)] := by rw [unroll k];rfl
    have hj := headsize (show 0 < a (k+1) from (step k).1.1)
    rw [H,tape_add,tape_single,List.length_append]
    omega

lemma divergent : Filter.Tendsto (fun k => a (k+1)) Filter.atTop Filter.atTop := by
  rw [←Nat.cofinite_eq_atTop]
  apply Function.Injective.tendsto_cofinite
  intro i j e
  change a (i+1) = a (j+1) at e
  have ha (k N : ℕ) (hk : k < N) : (terms N).getD k 0 = a (k+1) := by
    simpa using terms_getD_eq_a (n:=k+1) (N:=N) (by omega) (by omega)
  let N := i+j+1
  have hi : i < N := by unfold N;omega
  have hj : j < N := by unfold N;omega
  rw [←ha i N hi,←ha j N hj,List.getD_eq_getElem _ _ (by rw [terms_length];exact hi),
    List.getD_eq_getElem _ _ (by rw [terms_length];exact hj)] at e
  exact (good N).1.1.getElem_inj_iff.mp e

noncomputable def stream (k : ℕ) := tape (terms k)
def Supports (p : ℕ) (u : ℕ → ℕ) :=
  (∀ i, u i < 10) ∧ (p = 0 → u 0 ≠ 0)

lemma large_word (s : ℕ → ℕ) (h : Supports 0 s) (n : ℕ) :
    ∃ m : ℕ, 0 < m ∧ (word m).length = n+1 ∧ ∀ j < n+1, (word m).getD j 0 = s j := by
  let t := (List.range (n+1)).map s
  have ht : t = s 0 :: (List.range n).map (fun i => s (i+1)) := by
    simp [t,List.range_succ_eq_map,Function.comp_def]
  have hd : ∀ x ∈ t, x < 10 := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact h.1 i
  rw [ht] at hd
  obtain ⟨m,hm,e⟩ := encode (h.2 rfl) hd
  rw [←ht] at e
  exact ⟨m,hm, by rw [e];simp [t],fun j hj => by rw [e];exact atSeg s hj⟩

end Erasure

namespace Erasure
lemma hit {m k : ℕ} (hp : 0 < m) (hf : Fits (tape (terms k)) m) (h : m ≤ a (k+1)) :
    ∃ n, 1 ≤ n ∧ a n = m := by
  rcases h.eq_or_lt with e|e
  · exact ⟨k+1,by omega,e.symm⟩
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (earlier hp hf e)
  have hk := terms_length k
  refine ⟨i+1,by omega,?_⟩
  rw [←terms_getD_eq_a (N:=k) (by omega) (by omega),Nat.add_sub_cancel,
    List.getD_eq_getElem _ _ hi,he]
lemma word_bound (m j : ℕ) : (word m).getD j 0 < 10 := by
  by_cases h : j < (word m).length
  · rw [List.getD_eq_getElem _ _ h]
    exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp (List.getElem_mem h))
  rw [List.getD_eq_default _ _ (by omega)]
  decide
end Erasure

/-!
# Lifting a block to a suffix of an actual term of OEIS A303462

Liuning Peng (Magicalliuning), with OpenAI Codex.
Uses the local criterion and encoding lemmas of @Ho2ru on the Left to Solve board.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section

def cut (k : ℕ) := (stream k).length
def D (i : ℕ) := (stream (i+1)).getD i 0
def W (k : ℕ) := word (a (k+1))

theorem append (k : ℕ) : stream (k+1) = stream k ++ W k := by
  have e : terms (k+1) = terms k ++ [a (k+1)] := by rw [unroll k]; rfl
  simp only [stream, e, tape_add, tape_single, W]

theorem add (k : ℕ) : cut (k+1) = cut k + (W k).length := by
  simp only [cut, append, List.length_append]

theorem mono : StrictMono cut := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [add]
  exact Nat.lt_add_of_pos_right (headsize (step k).1.1)

theorem stable {i k : ℕ} (hi : i < cut k) : (stream k).getD i 0 = D i := by
  have keep {u v : ℕ} (h : u ≤ v) (hb : i < cut u) :
      (stream v).getD i 0 = (stream u).getD i 0 := by
    induction v, h using Nat.le_induction with
    | base => rfl
    | succ v huv ih =>
      rw [append, List.getD_append _ _ _ _ (hb.trans_le (mono.monotone huv)), ih]
  rcases le_total k (i+1) with e|e
  · exact (keep e hi).symm
  · exact keep e (lt_of_lt_of_le (by omega) (longer_tape _))

theorem digit (k j : ℕ) (hj : j < (W k).length) :
    D (cut k+j) = (W k).getD j 0 := by
  rw [←stable (k:=k+1) (by rw [add]; omega), append,
    List.getD_append_right _ _ _ _ (by unfold cut; omega)]
  simp [cut]

theorem bounded (i : ℕ) : D i < 10 := by
  have e : i < (stream (i+1)).length := lt_of_lt_of_le (by omega) (longer_tape _)
  rw [D, List.getD_eq_getElem _ _ e]
  exact tape_mem (List.getElem_mem _)

theorem shorter {x y : ℕ} (h : (word x).length < (word y).length) : x < y := by
  simp only [word, List.length_reverse] at h
  by_contra! hn
  exact h.not_ge ((Nat.digits_length_le_iff (by decide : 1 < 10) y).mpr
    (lt_of_le_of_lt hn (Nat.lt_base_pow_length_digits (by decide))))

theorem wide (b : ℕ) : ∃ K, ∀ k ≥ K, b < (W k).length := by
  obtain ⟨K,h⟩ := Filter.eventually_atTop.1
    (divergent.eventually (Filter.eventually_ge_atTop (10^b)))
  refine ⟨K,fun k hk => ?_⟩
  have e : 10^b ≤ a (k+1) := h k hk
  simp only [W,word,List.length_reverse]
  exact lt_of_not_ge (fun le => e.not_gt
    ((Nat.digits_length_le_iff (by decide : 1 < 10) _).mp le))

/-- The one-step construction in the board's 'grow' proof has exactly L+1 digits. -/
theorem cap (k : ℕ) : (W k).length ≤ cut k + 1 := by
  let s := stream k
  have h := good k
  have d : ∀ c ∈ s, c < 10 := fun _ hc => tape_mem hc
  have hd := next_lt d
  obtain ⟨r,hl,hr,hs⟩ := fill_more s.length (fill_one h.1.2.2)
    (by change ∀ c ∈ s ++ [Erasure.next s], c < 10
        simpa [or_imp,forall_and] using And.intro d hd)
  obtain ⟨m,hm,hw⟩ := encode (r:=r) (show Erasure.next s ≠ 0 from h.2) (by simpa using And.intro hd hr)
  have lm : (word m).length = cut k + 1 := by rw [hw,List.length_cons,hl]; rfl
  have hf : Fits s m := by
    rw [Fits, hw, show s ++ (Erasure.next s :: r) = (s ++ [Erasure.next s]) ++ r by simp]
    refine ⟨hs,?_⟩
    rw [Erasure.next, if_neg (by simp only [List.length_append,List.length_singleton,hl]; omega)]
    decide
  have hn : m ∉ terms k := by
    intro he
    have le : (word m).length ≤ cut k := size he
    omega
  have le : a (k+1) ≤ m := (step k).2 (show Fresh _ _ from ⟨hm,hn,hf⟩)
  rw [←lm]
  exact le_of_not_gt (fun ht => le.not_gt (shorter ht))

/-- A prescribed block starting on an odd absolute digit, ending on an even one.
The suffix is in the real inventory before k, with a (possibly different) start parity. -/
theorem lift {k x n : ℕ} (left : cut k + 1 < 2*x)
    (right : 2*(x+n)+1 < cut (k+1)) (g : ℕ → ℕ) (hg : ∀ j, g j < 10) :
    ∃ i < k, ∃ o, o + (2*n+2) = (W i).length ∧
      2*x = cut k + o + 1 ∧
      ∀ j < 2*n+2, (W i).getD (o+j) 0 =
        if j%2 = 0 then g j else D (x+j/2) := by
  let o := 2*x - (cut k+1)
  let t := o+(2*n+2)
  have eo : 2*x = cut k + o + 1 := by unfold o; omega
  have et : cut k + t = 2*(x+n)+1 := by unfold t; omega
  rw [add] at right
  have lim := cap k
  have ht : t ≤ cut k := by omega
  let f (j : ℕ) := if (cut k+j)%2 = 0 then D ((cut k+j)/2)
    else if j < o then 1 else g (j-o)
  have hf : Supports 0 f := by
    constructor
    · intro j
      unfold f
      split
      · exact bounded _
      split
      · decide
      exact hg _
    · intro _
      unfold f
      split
      · rename_i he
        have h0 : Erasure.next (stream k) ≠ 0 := (good k).2
        rw [Erasure.next, if_pos (by change 0 < cut k ∧ cut k%2 = 0; omega),
          stable (by change cut k / 2 < cut k; omega)] at h0
        simpa [cut] using h0
      · rw [if_pos (by omega)]
        decide
  obtain ⟨m,hm,hl,hw⟩ := large_word f hf (t-1)
  rw [Nat.sub_add_cancel (by unfold t; omega : 1 ≤ t)] at hl hw
  have hfits : Fits (stream k) m := by
    constructor
    · intro i hi
      rw [List.length_append,hl] at hi
      change 2*i < cut k+t at hi
      rw [List.getD_append _ _ _ i (by change i < cut k; omega)]
      by_cases h : 2*i < cut k
      · rw [List.getD_append _ _ _ _ h]
        exact (good k).1.2.2 i h
      · rw [List.getD_append_right _ _ _ _ (by change cut k ≤ 2*i; omega),
          hw _ (by change 2*i-cut k < t; omega),stable (by omega)]
        change f (2*i-cut k) = D i
        unfold f
        rw [Nat.add_sub_of_le (by omega : cut k ≤ 2*i),if_pos (by omega),
          show 2*i/2 = i by omega]
    · rw [Erasure.next,if_neg (by rw [List.length_append,hl];change ¬(0 < cut k+t ∧ (cut k+t)%2=0); omega)]
      decide
  have lt : m < a (k+1) := shorter (by rw [hl]; change t < (W k).length; omega)
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (earlier hm hfits lt)
  have ik := hi
  rw [terms_length] at ik
  have aw : W i = word m := by
    have e := terms_getD_eq_a (n:=i+1) (N:=k) (by omega) (by omega)
    rw [Nat.add_sub_cancel,List.getD_eq_getElem _ _ hi,he] at e
    rw [W, ←e]
  refine ⟨i,ik,o,by rw [aw,hl],eo,?_⟩
  intro j hj
  rw [aw,hw _ (by unfold t; omega)]
  unfold f
  split
  · rw [if_neg (by omega),show (cut k+(o+j))/2 = x+j/2 by omega]
  · rw [if_neg (by omega), Nat.add_sub_cancel_left,if_pos (by omega)]
end
end Suffix303

/-!
# Arbitrary suffixes in the A303462 orbit

Liuning Peng (Magicalliuning), with OpenAI Codex.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section

/-- Repeated blocks in the digit stream, on a fixed grid. -/
def Grid (f : ℕ → ℕ) (t p : ℕ) : Prop :=
  ∀ r b : ℕ, ∃ x ≥ b, ∀ i ≤ r, ∀ j < t, D (x+p*i+j) = f j

theorem locate (u : ℕ) : ∃ k, cut k ≤ u ∧ u < cut (k+1) := by
  have e : ∃ k, u < cut k := ⟨u+1, lt_of_lt_of_le (by omega) (longer_tape _)⟩
  have h := Nat.find_spec e
  have z : cut 0 = 0 := rfl
  cases eq : Nat.find e with
  | zero => rw [eq,z] at h; omega
  | succ k =>
    rw [eq] at h
    exact ⟨k, le_of_not_gt (fun ht => by have := Nat.find_min' e (m:=k) ht; omega),h⟩

/-- Two well-separated copies guarantee enough room in one actual chunk. -/
theorem room (n b s : ℕ) (hs : b+n+2 ≤ s) :
    ∃ M, ∀ x ≥ M, ∃ k q, (q = x ∨ q = x+2*s) ∧
    cut k + b + 1 < 2*q ∧ 2*(q+n)+1 < cut (k+1) := by
  obtain ⟨K,hK⟩ := wide (4*s+2*n+b+4)
  refine ⟨cut K, ?_⟩
  intro x hx
  obtain ⟨k,hk,he⟩ := locate (2*(x+s))
  have hkK : K ≤ k := by
    by_contra! h
    have := mono.monotone (show k+1 ≤ K by omega)
    omega
  have len := hK k hkK
  have eq := add k
  by_cases h : cut k + b + 1 < 2*x
  · exact ⟨k,x,.inl rfl,h,by omega⟩
  · exact ⟨k,x+2*s,.inr rfl,by omega,by omega⟩

theorem insert {f : ℕ → ℕ} {t p : ℕ} (hp : 0 < p) (H : Grid f t p)
    (r b n : ℕ) (g : ℕ → ℕ) (hg : ∀ j, g j < 10) :
    ∃ i o, b < o ∧ o + (2*n+2) = (W i).length ∧
    ∀ a ≤ r, ∀ j < t, 2*(p*a+j)+2 ≤ 2*n+2 →
      (W i).getD (o+(2*(p*a+j)+1)) 0 = f j ∧
      (W i).getD (o+2*(p*a+j)) 0 = g (2*(p*a+j)) := by
  let v := b+n+2
  let s := p*v
  have hs : b+n+2 ≤ s := Nat.le_mul_of_pos_left _ hp
  obtain ⟨M, hM⟩ := room n b s hs
  obtain ⟨x,hx,h⟩ := H (2*v+r) M
  obtain ⟨k,q,hq,hl,hr⟩ := hM x hx
  obtain ⟨i,_,o,ho,eo,hw⟩ := lift (by omega : cut k+1 < 2*q) hr g hg
  refine ⟨i,o,by omega,ho,?_⟩
  intro a ha j hj hb
  have he : D (q+(p*a+j)) = f j := by
    rcases hq with e|e
    · rw [e, ←Nat.add_assoc]
      exact h a (by omega) j hj
    · rw [e,show x+2*s+(p*a+j) = x+p*(2*v+a)+j by unfold s; ring]
      exact h (2*v+a) (by omega) j hj
  rw [hw _ (by omega), hw _ (by omega), if_neg (by omega),if_pos (by omega),
    show (2*(p*a+j)+1)/2 = p*a+j by omega, he]
  exact ⟨rfl,rfl⟩

/-- For every pattern length one grid spacing works for *all* patterns.
The first digit of a copy is placed in a free slot. -/
theorem grids (t : ℕ) :
    ∃ p > t, ∀ f : ℕ → ℕ, (∀ j, f j < 10) → Grid f t p := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases hz : t = 0
    · exact ⟨1,by omega,fun _ _ _ b => ⟨b,le_rfl,by intro i hi j hj; omega⟩⟩
    obtain ⟨p,hp,h⟩ := ih (t/2) (by omega)
    refine ⟨2*p,by omega,?_⟩
    intro f hf r b
    let F := fun j => f (2*j+1)
    let g := fun j => f (j % (2*p))
    let n := p*r+t
    -- Record the whole even-slot prescription too, including a last unpaired digit.
    let v := b+n+2
    let s := p*v
    have hs : b+n+2 ≤ s := Nat.le_mul_of_pos_left _ (by omega : 0 < p)
    obtain ⟨M,hM⟩ := room n b s hs
    obtain ⟨x,hx,H⟩ := h F (fun _ => hf _) (2*v+r) M
    obtain ⟨k,q,hq,hl,hr⟩ := hM x hx
    obtain ⟨i,_,o,ho,eo,hw⟩ := lift (by omega : cut k+1 < 2*q) hr g (fun _ => hf _)
    refine ⟨cut i+o, by omega, ?_⟩
    intro a ha j hj
    have hb : p*a ≤ p*r := Nat.mul_le_mul_left _ ha
    have lt : 2*p*a+j < 2*n+2 := by unfold n; rw [Nat.mul_assoc]; omega
    rw [show cut i+o+2*p*a+j = cut i+(o+(2*p*a+j)) by omega,
        digit i _ (by omega),hw _ lt]
    rw [Nat.mul_assoc]
    split
    · unfold g
      rw [show 2*(p*a)+j = j+2*p*a by ring,Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega : j < 2*p)]
    · have jj : j/2 < t/2 := by omega
      have he : D (q+(p*a+j/2)) = F (j/2) := by
        rcases hq with e|e
        · rw [e, ←Nat.add_assoc]
          exact H a (by omega) _ jj
        · rw [e,show x+2*s+(p*a+j/2) = x+p*(2*v+a)+j/2 by unfold s; ring]
          exact H (2*v+a) (by omega) _ jj
      rw [show (2*(p*a)+j)/2 = p*a+j/2 by omega,he]
      unfold F
      rw [show 2*(j/2)+1 = j by omega]

theorem even_suffix (t : ℕ) (f : ℕ → ℕ) (hf : ∀ j, f j < 10) (b : ℕ) :
    ∃ i o, b < o ∧ o + (2*t+2) = (W i).length ∧
    ∀ j < 2*t+2, (W i).getD (o+j) 0 = f j := by
  obtain ⟨p,hp,H⟩ := grids (t+1)
  obtain ⟨i,o,ho,he,hw⟩ := insert (by omega : 0 < p)
    (H (fun j => f (2*j+1)) (fun _ => hf _)) 0 b t f hf
  refine ⟨i,o,ho,he,?_⟩
  intro j hj
  have e := hw 0 le_rfl (j/2) (by omega) (by simp only [Nat.mul_zero]; omega)
  simp only [Nat.mul_zero,Nat.zero_add] at e
  by_cases h : j%2 = 0
  · simpa only [show 2*(j/2) = j by omega] using e.2
  · simpa only [show 2*(j/2)+1 = j by omega] using e.1

/-- Every finite string, including one starting with zeros, is a suffix
of an arbitrarily late term. No normality or recurrence hypothesis. -/
theorem every_suffix (t : ℕ) (f : ℕ → ℕ) (hf : ∀ j, f j < 10) (B : ℕ) :
    ∃ i ≥ B, ∃ o, o+t = (W i).length ∧ ∀ j < t, (W i).getD (o+j) 0 = f j := by
  obtain ⟨i,o,ho,he,hw⟩ := even_suffix t (fun j => f (j-(t+2))) (fun _ => hf _) (cut B)
  have hi : B ≤ i := by
    by_contra! h
    have := mono.monotone (show i+1 ≤ B by omega)
    rw [add] at this
    omega
  refine ⟨i,hi,o+(t+2),by omega,?_⟩
  intro j hj
  rw [Nat.add_assoc,hw _ (by omega),Nat.add_sub_cancel_left]
end
end Suffix303

/-!
# A projected start in every family closed under shifts and inverse decimation

Liuning Peng (Magicalliuning), with OpenAI Codex.
This generalizes the periodic-orbit argument of @Ho2ru (A303462 board 2663211).
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section

/-- Lower bound on the *actual* inventory. Every binary free assignment to a
suffix yields a distinct term because suffixes of equal length can be read back. -/
theorem many {k x n : ℕ} (left : cut k + 1 < 2*x)
    (right : 2*(x+n)+1 < cut (k+1)) : 2^n ≤ k := by
  let write (f : Fin n → Fin 2) (j : ℕ) : ℕ := if h : j/2 < n then (f ⟨j/2,h⟩).val else 0
  have ex (f : Fin n → Fin 2) : ∃ i : Fin k, ∃ o, o + (2*n+2) = (W i.val).length ∧
      ∀ a : Fin n, (W i.val).getD (o+2*a.val) 0 = (f a).val := by
    have bd (j : ℕ) : write f j < 10 := by
      unfold write
      split
      · rename_i h
        exact lt_trans (f ⟨j/2,h⟩).isLt (by decide)
      · decide
    obtain ⟨i,hi,o,he,_,H⟩ := lift left right (write f) bd
    refine ⟨⟨i,hi⟩,o,he,?_⟩
    intro a
    change (W i).getD (o+2*a.val) 0 = _
    rw [H _ (by omega),if_pos (by omega)]
    simp [write,a.isLt]
  choose atIndex off h using ex
  have inj : Function.Injective atIndex := by
    intro f g eq
    have a := (h f).1
    rw [eq] at a
    have b := (h g).1
    have eo : off f = off g := by omega
    funext j
    apply Fin.ext
    rw [←(h f).2 j,←(h g).2 j,eq,eo]
  simpa using Fintype.card_le_of_injective atIndex inj

def Shadow (F : (ℕ → ℕ) → Prop) (x n : ℕ) : Prop :=
  ∃ f, F f ∧ ∀ j < n, D (x+j) = f j

def headAt (k : ℕ) := (cut k+1)/2

structure Rays (F : (ℕ → ℕ) → Prop) : Prop where
  nonempty : ∃ f, F f
  decimal : ∀ f, F f → ∀ j, f j < 10
  shift : ∀ f, F f → ∀ s : ℕ, F (fun j => f (s+j))
  inflate : ∀ f, F f → ∃ g, F g ∧ ∀ j, g (2*j+1) = f j

variable {F : (ℕ → ℕ) → Prop}

/-- A late factor avoiding the designated projected cuts expands. Only a fixed
margin is lost and the end of the new factor is at most twice the old end. -/
theorem expand (A : Rays F) {B h x d c : ℕ} (hc : c = cut B+h+5)
    (bad : ∀ k ≥ B, ¬ Shadow F (headAt k) h)
    (late : cut B ≤ x) (block : Shadow F x (2*c+d)) :
    2^d ≤ 2*x ∧ ∃ y ≥ cut B, y+(2*c+2*d) ≤ 2*(x+(2*c+d)) ∧
      Shadow F y (2*c+2*d) := by
  obtain ⟨f,hf,e⟩ := block
  obtain ⟨k,hk,hr⟩ := locate (2*x)
  have hB : B ≤ k+1 := by
    by_contra! hn
    have := mono.monotone hn.le
    omega
  have gap : x + (2*c+d) < headAt (k+1) + h := by
    by_contra! hn
    apply bad (k+1) hB
    let s := headAt (k+1)-x
    refine ⟨_,A.shift _ hf s,?_⟩
    intro j hj
    have hs : headAt (k+1) = x+s := by unfold s headAt;omega
    rw [hs,Nat.add_assoc]
    exact e _ (by omega)
  unfold headAt at gap
  let s := cut B+2
  let z := x+s
  let n := c+d
  have left : cut k+1 < 2*z := by unfold z s; omega
  have right : 2*(z+n)+1 < cut (k+1) := by unfold z s n; omega
  have count : 2^d ≤ 2*x :=
    (Nat.pow_le_pow_right (by decide) (by unfold n;omega : d ≤ n)).trans
      ((many left right).trans ((show k ≤ cut k from longer_tape k).trans hk))
  obtain ⟨g,hg,eg⟩ := A.inflate _ (A.shift _ hf s)
  obtain ⟨i,ik,o,len,eo,hw⟩ := lift left right g (A.decimal _ hg)
  have endi := mono.monotone (show i+1 ≤ k by omega)
  rw [add] at endi
  refine ⟨count,cut i+o,?_,?_,g,hg,?_⟩
  · unfold z s at eo;omega
  · unfold n at len; omega
  intro j hj
  have lj : j < 2*n+2 := by unfold n;omega
  rw [Nat.add_assoc,digit _ _ (by omega),hw _ lj]
  split
  · rfl
  · have gj : g j = f (s+j/2) := by
      have E := eg (j/2)
      rw [show 2*(j/2)+1=j by omega] at E
      exact E
    rw [gj,show z + j/2 = x+(s+j/2) by unfold z;omega]
    exact e _ (by unfold s; omega)

/-- Arbitrarily late projected starts realize arbitrarily long prefixes
from the family. Which ray, and which parity, may depend on the cut. -/
theorem projected (A : Rays F) (B h : ℕ) :
    ∃ k ≥ B, Shadow F (headAt k) h := by
  by_contra! bad
  let c := cut B+h+5
  obtain ⟨f,hf⟩ := A.nonempty
  obtain ⟨i,hi,o,ho,hw⟩ := every_suffix (2*c+1) f (A.decimal _ hf) B
  let C := cut i+o+(2*c+1)
  have build (m : ℕ) : ∃ d ≥ m+1, ∃ x ≥ cut B, x+(2*c+d) ≤ C*d ∧ Shadow F x (2*c+d) := by
    induction m with
    | zero =>
      have := mono.monotone hi
      refine ⟨1,le_rfl,cut i+o,by omega,by simp [C],f,hf,?_⟩
      intro j hj
      rw [Nat.add_assoc,digit _ _ (by omega),hw j hj]
    | succ m ih =>
      obtain ⟨d,hd,x,hx,hc,H⟩ := ih
      obtain ⟨y,hy,le,hh⟩ := (expand A rfl bad hx H).2
      exact ⟨2*d,by omega,y,hy,by rw [show C*(2*d) = 2*(C*d) by ring];omega,hh⟩
  obtain ⟨d,hd,x,hx,hc,H⟩ := build (8*C+4)
  have lo := (expand A rfl bad hx H).1
  have u : d/2+1 ≤ 2^(d/2) := Nat.lt_two_pow_self
  have sq : (d/2+1)^2 ≤ 2^d := by
    have t := Nat.pow_le_pow_left u 2
    rw [←pow_mul] at t
    exact t.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h1 : d ≤ 2*(d/2+1) := by omega
  have h2 : 4*C < d/2+1 := by omega
  nlinarith [Nat.mul_le_mul_left C h1, Nat.mul_lt_mul_of_pos_right h2 (show 0 < d/2+1 by omega)]

private theorem const_rays {c : ℕ} (hc : c < 10) : Rays (fun f => f = fun _ => c) :=
  ⟨⟨fun _ => c, rfl⟩,
   fun f hf _ => by subst hf; exact hc,
   fun f hf _ => by subst hf; rfl,
   fun f hf => ⟨fun _ => c, rfl, fun _ => by subst hf; rfl⟩⟩

private theorem repunit_attained_proj {c d : ℕ} (hc1 : 1 ≤ c) (hc9 : c < 10) (hd : 1 ≤ d) :
    ∃ i ≥ 1, a i = c * (10 ^ d - 1) / 9 := by
  have hval : ∃ m : ℕ, 1 ≤ m ∧ word m = List.replicate d c ∧ m = c * (10 ^ d - 1) / 9 := by
    obtain ⟨m, hmp, hwm⟩ := encode (d := c) (r := List.replicate (d - 1) c) (by omega)
      (fun x hx => by
        simp only [List.mem_cons, List.mem_replicate] at hx
        rcases hx with rfl | ⟨_, rfl⟩ <;> exact hc9)
    have hrep : word m = List.replicate d c := by
      rw [hwm, ← List.replicate_succ, Nat.sub_add_cancel hd]
    have hof : ∀ n : ℕ, 9 * Nat.ofDigits 10 (List.replicate n c) = c * (10 ^ n - 1) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [List.replicate_succ, Nat.ofDigits_cons]
        have h1 : 1 ≤ 10 ^ n := Nat.one_le_pow _ _ (by decide)
        have h2 : 1 ≤ 10 ^ (n + 1) := Nat.one_le_pow _ _ (by decide)
        rw [pow_succ'] at h2 ⊢
        zify [h1, h2] at ih ⊢; linarith
    have hm9 : 9 * m = c * (10 ^ d - 1) := by
      have hdm : Nat.digits 10 m = List.replicate d c := by
        have := congrArg List.reverse hrep
        simpa [word] using this
      rw [← Nat.ofDigits_digits 10 m, hdm]; exact hof d
    exact ⟨m, hmp, hrep, by omega⟩
  obtain ⟨m, hmp, hrep, hm_eq⟩ := hval
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (divergent.eventually (Filter.eventually_ge_atTop (m + 1)))
  let K₀ := max K₁ (d + 2)
  obtain ⟨k, hk, f, hf, hD⟩ := projected (const_rays hc9) K₀ (d + 2)
  subst hf
  have hk_cut : d + 1 < cut k := by
    have : k ≤ cut k := longer_tape k
    have : d + 2 ≤ k := le_trans (le_max_right _ _) hk
    omega
  have hfits : Fits (stream k) m := by
    constructor
    · intro u hu
      rw [List.length_append, hrep, List.length_replicate] at hu
      change 2 * u < cut k + d at hu
      rw [List.getD_append _ _ _ u (by change u < cut k; omega)]
      by_cases hu0 : 2 * u < cut k
      · rw [List.getD_append _ _ _ _ hu0]
        exact (good k).1.2.2 u hu0
      · rw [List.getD_append_right _ _ _ _ (by change cut k ≤ 2 * u; omega),
          stable (by omega)]
        change (word m).getD (2 * u - cut k) 0 = D u
        rw [hrep, List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
        have hu_ge : headAt k ≤ u := by unfold headAt; omega
        have hu_lt : u - headAt k < d + 2 := by unfold headAt; omega
        have hEq := hD (u - headAt k) hu_lt
        rw [show headAt k + (u - headAt k) = u by omega] at hEq
        exact hEq.symm
    · rw [Erasure.next]
      by_cases hne : 0 < (stream k ++ word m).length ∧ (stream k ++ word m).length % 2 = 0
      · rw [if_pos hne]
        rw [List.length_append, hrep, List.length_replicate] at hne ⊢
        change 0 < cut k + d ∧ (cut k + d) % 2 = 0 at hne
        change (stream k ++ List.replicate d c).getD ((cut k + d) / 2) 0 ≠ 0
        rw [List.getD_append _ _ _ _ (by change (cut k + d) / 2 < cut k; omega),
          stable (by omega)]
        have hidx_ge : headAt k ≤ (cut k + d) / 2 := by unfold headAt; omega
        have hidx_lt : (cut k + d) / 2 - headAt k < d + 2 := by unfold headAt; omega
        have hEq := hD ((cut k + d) / 2 - headAt k) hidx_lt
        dsimp only at hEq
        rw [show headAt k + ((cut k + d) / 2 - headAt k) = (cut k + d) / 2 by omega] at hEq
        rw [hEq]; omega
      · rw [if_neg hne]; decide
  have hlt : m < a (k + 1) := lt_of_lt_of_le (by omega) (hK₁ k (le_trans (le_max_left _ _) hk))
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (earlier hmp hfits hlt)
  have ha_eq : a (i + 1) = m := by
    have eq := terms_getD_eq_a (n := i + 1) (N := k) (by omega) (by rw [terms_length] at hi; omega)
    rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi, he] at eq
    exact eq.symm
  exact ⟨i + 1, by omega, ha_eq.trans hm_eq⟩

private theorem even_len_odd_zeros_proj {m : ℕ} (hm : 1 ≤ m)
    (heven : (Nat.digits 10 m).length % 2 = 0)
    (hzeros : ∀ t < (Nat.digits 10 m).length, t % 2 = 1 → (Nat.digits 10 m).reverse.getD t 0 = 0) :
    ∃ i ≥ 1, a i = m := by
  have hlen_w : (word m).length = (Nat.digits 10 m).length := by unfold word; simp
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (divergent.eventually (Filter.eventually_ge_atTop (m + 1)))
  let d := (word m).length
  let K₀ := max K₁ (d + 2)
  obtain ⟨k, hk, f, hf, hD⟩ := projected (const_rays (c := 0) (by decide)) K₀ (d + 2)
  subst hf
  have hk_cut : d + 1 < cut k := by
    have : k ≤ cut k := longer_tape k
    have : d + 2 ≤ k := le_trans (le_max_right _ _) hk
    omega
  have hpar_odd : cut k % 2 = 1 := by
    by_contra hnot_odd
    have hpar_even : cut k % 2 = 0 := by omega
    have hnext : Erasure.next (stream k) ≠ 0 := (good k).2
    rw [Erasure.next] at hnext
    have hne : 0 < (stream k).length ∧ (stream k).length % 2 = 0 := by
      change 0 < cut k ∧ cut k % 2 = 0; omega
    rw [if_pos hne] at hnext
    have hget : (stream k).getD ((stream k).length / 2) 0 = D (headAt k) := by
      change (stream k).getD (cut k / 2) 0 = D (headAt k)
      rw [stable (by omega)]
      congr 1; unfold headAt; omega
    rw [hget] at hnext
    exact hnext (by simpa using hD 0 (by omega))
  have hfits : Fits (stream k) m := by
    constructor
    · intro u hu
      rw [List.length_append] at hu
      change 2 * u < cut k + d at hu
      rw [List.getD_append _ _ _ u (by change u < cut k; omega)]
      by_cases hu0 : 2 * u < cut k
      · rw [List.getD_append _ _ _ _ hu0]
        exact (good k).1.2.2 u hu0
      · rw [List.getD_append_right _ _ _ _ (by change cut k ≤ 2 * u; omega),
          stable (by omega)]
        change (word m).getD (2 * u - cut k) 0 = D u
        have hz := hzeros (2 * u - cut k) (by omega) (by omega)
        change (word m).getD (2 * u - cut k) 0 = 0 at hz
        rw [hz]
        have hu_ge : headAt k ≤ u := by unfold headAt; omega
        have hu_lt : u - headAt k < d + 2 := by unfold headAt; omega
        have hEq := hD (u - headAt k) hu_lt
        rw [show headAt k + (u - headAt k) = u by omega] at hEq
        exact hEq.symm
    · rw [Erasure.next]
      have hodd_tot : ¬(0 < (stream k ++ word m).length ∧ (stream k ++ word m).length % 2 = 0) := by
        rw [List.length_append]
        change ¬(0 < cut k + (word m).length ∧ (cut k + (word m).length) % 2 = 0)
        omega
      rw [if_neg hodd_tot]; decide
  have hlt : m < a (k + 1) := lt_of_lt_of_le (by omega) (hK₁ k (le_trans (le_max_left _ _) hk))
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (earlier hm hfits hlt)
  have ha_eq : a (i + 1) = m := by
    have eq := terms_getD_eq_a (n := i + 1) (N := k) (by omega) (by rw [terms_length] at hi; omega)
    rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi, he] at eq
    exact eq.symm
  exact ⟨i + 1, by omega, ha_eq⟩

end
end Suffix303


namespace Trace20
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure

def Slot (s w : List ℕ) : Prop :=
  (∀ j < w.length, (s.length + j) % 2 = 0 →
    w.getD j 0 = s.getD ((s.length + j) / 2) 0) ∧
  ((s.length + w.length) % 2 = 0 → s.getD ((s.length + w.length) / 2) 0 ≠ 0)

theorem slot_iff {s : List ℕ} {m} (h : SelfSimilar s) (hl : (word m).length < s.length) :
    Fits s m ↔ Slot s (word m) := by
  have e : Erasure.next (s ++ word m) ≠ 0 ↔
      ((s.length + (word m).length) % 2 = 0 → s.getD ((s.length + (word m).length) / 2) 0 ≠ 0) := by
    rw [Erasure.next, List.length_append, List.getD_append _ _ _ _ (by omega)]
    split <;> simp_all
    omega
  unfold Fits Slot
  rw [e]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro hf j hj he
    have p := hf ((s.length + j) / 2) (by rw [List.length_append]; omega)
    rw [show 2 * ((s.length + j) / 2) = s.length + j by omega,
      List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ (by omega)] at p
    exact p
  · intro hw i hi
    rw [List.length_append] at hi
    rw [List.getD_append _ _ _ i (by omega)]
    by_cases hm : 2 * i < s.length
    · rw [List.getD_append _ _ _ _ hm]
      exact h i hm
    · rw [List.getD_append_right _ _ _ _ (by omega)]
      have p := hw (2 * i - s.length) (by omega) (by omega)
      rwa [show (s.length + (2 * i - s.length)) / 2 = i by omega] at p

def legal (s : List ℕ) (m : ℕ) : Bool :=
  let v := s ++ word m
  decide (Erasure.next v ≠ 0) &&
  (List.range v.length).all (fun i => decide (2 * i < v.length → v.getD (2 * i) 0 = v.getD i 0))

theorem legal_iff (s : List ℕ) (m : ℕ) : legal s m = true ↔ Fits s m := by
  simp only [legal, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  exact ⟨fun h => ⟨fun i hi => h.2 i (by omega) hi, h.1⟩,
    fun h => ⟨h.2, fun i _ hi => h.1 i hi⟩⟩

def short (s w : List ℕ) : Bool :=
  decide (w.length < s.length) &&
  (List.range w.length).all (fun j => decide ((s.length + j) % 2 = 0 →
    w.getD j 0 = s.getD ((s.length + j) / 2) 0)) &&
  decide ((s.length + w.length) % 2 = 0 → s.getD ((s.length + w.length) / 2) 0 ≠ 0)

theorem short_iff (s w : List ℕ) : short s w = true ↔ w.length < s.length ∧ Slot s w := by
  simp only [short, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Slot, and_assoc]

def fits (s : List ℕ) (m : ℕ) : Bool :=
  if (word m).length < s.length then short s (word m) else legal s m

theorem fits_iff {s : List ℕ} (hs : SelfSimilar s) (m) : fits s m = true ↔ Fits s m := by
  unfold fits
  split
  · rename_i h
    rw [short_iff, slot_iff hs h]
    simp only [h, true_and]
  · exact legal_iff _ _

def trial (l : List ℕ) (x : ℕ) : Bool :=
  decide (0 < x) && fits (tape l) x && !l.contains x

theorem trial_iff {l : List ℕ} (hl : Good l) (x) : trial l x = true ↔ Fresh l x := by
  simp [trial, fits_iff hl.1.2.2, Fresh, and_assoc, and_left_comm, and_comm]

def wins (l : List ℕ) (x : ℕ) : Bool :=
  trial l x && (List.range x).all fun y => !(trial l y)

theorem wins_at (k x : ℕ) (h : wins (terms k) x = true) : a (k + 1) = x := by
  rw [wins, Bool.and_eq_true, List.all_eq_true] at h
  have le : a (k + 1) ≤ x := (step k).2 ((trial_iff (good k) _).mp h.1)
  rcases le.eq_or_lt with e | e
  · exact e
  have hb := h.2 _ (List.mem_range.mpr e)
  rw [(trial_iff (good k) _).mpr (step k).1] at hb
  contradiction

def replay (l : List ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => wins l x && replay (l ++ [x]) xs

theorem authentic {k : ℕ} {xs : List ℕ} (h : replay (terms k) xs = true) :
    terms (k + xs.length) = terms k ++ xs := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    rw [replay, Bool.and_eq_true] at h
    have hx := wins_at _ _ h.1
    have eq : terms (k + 1) = terms k ++ [x] := by rw [← hx, unroll k]; rfl
    rw [← eq] at h
    rw [List.length_cons, show k + (xs.length + 1) = k + 1 + xs.length by omega,
      ih h.2, eq, List.append_assoc]
    rfl

def data20 : List ℕ :=
  [1, 2, 20, 200, 3, 210, 10, 4, 30, 21, 100, 5, 110, 6, 40, 300, 7, 22, 11, 120]

set_option maxHeartbeats 1200000 in
theorem cert20 : replay [] data20 = true := by decide +kernel

theorem actual20 : terms 20 = data20 := authentic (k := 0) (xs := data20) cert20

theorem check_at {k x : ℕ} (hk : k < 20) (eq : data20.getD k 0 = x) : a (k + 1) = x := by
  rw [← terms_getD_eq_a (n := k + 1) (N := 20) (by omega) (by omega), actual20, Nat.add_sub_cancel]
  exact eq

private lemma eq_of_bounds {x k d : ℕ} (hlo : 10 ^ k ≤ x) (hhi : x < 10 ^ (k + 1))
    (hd_lo : 10 ^ d ≤ x) (hd_hi : x < 10 ^ (d + 1)) : k = d := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : 10 ^ (k + 1) ≤ 10 ^ d := Nat.pow_le_pow_right (by decide) hlt
    omega
  · have : 10 ^ (d + 1) ≤ 10 ^ k := Nat.pow_le_pow_right (by decide) hgt
    omega

theorem descent_le_20 :
    ∀ n k : ℕ, 1 ≤ n → n ≤ 20 → 10 ^ k ≤ a n → a n < 10 ^ (k + 1) →
      0 < a n % 10 ^ k →
      ∃ j : ℕ, 1 ≤ j ∧ a j < a n ∧ a j % 10 ^ k = a n % 10 ^ k := by
  have ha1 : a 1 = 1 := check_at (k := 0) (by decide) rfl
  have ha2 : a 2 = 2 := check_at (k := 1) (by decide) rfl
  have ha3 : a 3 = 20 := check_at (k := 2) (by decide) rfl
  have ha4 : a 4 = 200 := check_at (k := 3) (by decide) rfl
  have ha5 : a 5 = 3 := check_at (k := 4) (by decide) rfl
  have ha6 : a 6 = 210 := check_at (k := 5) (by decide) rfl
  have ha7 : a 7 = 10 := check_at (k := 6) (by decide) rfl
  have ha8 : a 8 = 4 := check_at (k := 7) (by decide) rfl
  have ha9 : a 9 = 30 := check_at (k := 8) (by decide) rfl
  have ha10 : a 10 = 21 := check_at (k := 9) (by decide) rfl
  have ha11 : a 11 = 100 := check_at (k := 10) (by decide) rfl
  have ha12 : a 12 = 5 := check_at (k := 11) (by decide) rfl
  have ha13 : a 13 = 110 := check_at (k := 12) (by decide) rfl
  have ha14 : a 14 = 6 := check_at (k := 13) (by decide) rfl
  have ha15 : a 15 = 40 := check_at (k := 14) (by decide) rfl
  have ha16 : a 16 = 300 := check_at (k := 15) (by decide) rfl
  have ha17 : a 17 = 7 := check_at (k := 16) (by decide) rfl
  have ha18 : a 18 = 22 := check_at (k := 17) (by decide) rfl
  have ha19 : a 19 = 11 := check_at (k := 18) (by decide) rfl
  have ha20 : a 20 = 120 := check_at (k := 19) (by decide) rfl
  intro n k hn hn20 hlo hhi hrem
  interval_cases n
  · rw [ha1] at hlo hhi hrem; obtain rfl := eq_of_bounds hlo hhi (d := 0) (by decide) (by decide); omega
  · rw [ha2] at hlo hhi hrem; obtain rfl := eq_of_bounds hlo hhi (d := 0) (by decide) (by decide); omega
  · rw [ha3] at hlo hhi hrem; obtain rfl := eq_of_bounds hlo hhi (d := 1) (by decide) (by decide); omega
  · rw [ha4] at hlo hhi hrem; obtain rfl := eq_of_bounds hlo hhi (d := 2) (by decide) (by decide); omega
  · rw [ha5] at hlo hhi hrem; obtain rfl := eq_of_bounds hlo hhi (d := 0) (by decide) (by decide); omega
  · rw [ha6] at hlo hhi hrem ⊢; obtain rfl := eq_of_bounds hlo hhi (d := 2) (by decide) (by decide)
    exact ⟨7, by decide, by rw [ha7]; decide, by rw [ha7]; decide⟩
  · rw [ha7] at hlo hhi hrem; obtain rfl := eq_of_bounds hlo hhi (d := 1) (by decide) (by decide); omega
  · rw [ha8] at hlo hhi hrem; obtain rfl := eq_of_bounds hlo hhi (d := 0) (by decide) (by decide); omega
  · rw [ha9] at hlo hhi hrem; obtain rfl := eq_of_bounds hlo hhi (d := 1) (by decide) (by decide); omega
  · rw [ha10] at hlo hhi hrem ⊢; obtain rfl := eq_of_bounds hlo hhi (d := 1) (by decide) (by decide)
    exact ⟨1, by decide, by rw [ha1]; decide, by rw [ha1]; decide⟩
  · rw [ha11] at hlo hhi hrem; obtain rfl := eq_of_bounds hlo hhi (d := 2) (by decide) (by decide); omega
  · rw [ha12] at hlo hhi hrem; obtain rfl := eq_of_bounds hlo hhi (d := 0) (by decide) (by decide); omega
  · rw [ha13] at hlo hhi hrem ⊢; obtain rfl := eq_of_bounds hlo hhi (d := 2) (by decide) (by decide)
    exact ⟨7, by decide, by rw [ha7]; decide, by rw [ha7]; decide⟩
  · rw [ha14] at hlo hhi hrem; obtain rfl := eq_of_bounds hlo hhi (d := 0) (by decide) (by decide); omega
  · rw [ha15] at hlo hhi hrem; obtain rfl := eq_of_bounds hlo hhi (d := 1) (by decide) (by decide); omega
  · rw [ha16] at hlo hhi hrem; obtain rfl := eq_of_bounds hlo hhi (d := 2) (by decide) (by decide); omega
  · rw [ha17] at hlo hhi hrem; obtain rfl := eq_of_bounds hlo hhi (d := 0) (by decide) (by decide); omega
  · rw [ha18] at hlo hhi hrem ⊢; obtain rfl := eq_of_bounds hlo hhi (d := 1) (by decide) (by decide)
    exact ⟨2, by decide, by rw [ha2]; decide, by rw [ha2]; decide⟩
  · rw [ha19] at hlo hhi hrem ⊢; obtain rfl := eq_of_bounds hlo hhi (d := 1) (by decide) (by decide)
    exact ⟨1, by decide, by rw [ha1]; decide, by rw [ha1]; decide⟩
  · rw [ha20] at hlo hhi hrem ⊢; obtain rfl := eq_of_bounds hlo hhi (d := 2) (by decide) (by decide)
    exact ⟨3, by decide, by rw [ha3]; decide, by rw [ha3]; decide⟩

end Trace20

open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure Suffix303

theorem OMA.solution : OMA.R_oeis_a303462_R1_H2_R2_H2_R3.H2 :=
  ⟨Trace20.descent_le_20,
   fun _ _ hc1 hc9 hd => repunit_attained_proj hc1 hc9 hd,
   fun _ hm hev hz => even_len_odd_zeros_proj hm hev hz⟩
