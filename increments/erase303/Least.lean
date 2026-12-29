import Trim
/-!
# Normal form of the least term carrying a prescribed decimal suffix

Liuning Peng (Magicalliuning), with OpenAI Codex.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section

theorem length_gap {i k : ℕ} (h : i ≤ k) : cut i + k ≤ cut k + i := by
  induction k,h using Nat.le_induction with
  | base => omega
  | succ k _ ih =>
    have := mono (show k < k+1 by omega)
    omega

theorem strict_cap {k : ℕ} (h : 3 ≤ k) : (W k).length < cut k := by
  by_contra! big
  have lk : k ≤ cut k := longer_tape _
  have ok : Supports 0 (atW k) := ⟨fun _ => word_bound _ _,fun _ => lead (step k).1.1⟩
  obtain ⟨m,hm,len,e⟩ := large_word _ ok (cut k-2)
  have lt : (word m).length < (W k).length := by omega
  have fit : Fits (stream k) m := by
    apply compatible lt
    · rw [len]
      exact fun j hj _ => e j hj
    · intro he;omega
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (earlier hm fit (shorter lt))
  have ik := hi
  rw [terms_length] at ik
  have eq := terms_getD_eq_a (n:=i+1) (N:=k) (by omega) (by omega)
  rw [Nat.add_sub_cancel,List.getD_eq_getElem _ _ hi,he] at eq
  have li : i ≤ cut i := longer_tape _
  have gap := length_gap (show i+1 ≤ k by omega)
  rw [add,W,←eq] at gap
  omega

theorem digits_mono (u v : List ℕ) (eq : u.length = v.length)
    (h : ∀ j < u.length, u.getD j 0 ≤ v.getD j 0) :
    Nat.ofDigits 10 u ≤ Nat.ofDigits 10 v := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih =>
    cases v with
    | nil => simp at eq
    | cons b v =>
      have hab : a ≤ b := h 0 (by simp)
      have tail : Nat.ofDigits 10 u ≤ Nat.ofDigits 10 v := by
        apply ih v (by simpa using eq)
        intro j hj
        exact h (j+1) (by simp [hj])
      rw [Nat.ofDigits_cons,Nat.ofDigits_cons]
      omega

theorem word_mono {x y : ℕ} (eq : (word x).length = (word y).length)
    (h : ∀ j < (word x).length, (word x).getD j 0 ≤ (word y).getD j 0) :
    x ≤ y := by
  simp only [word,List.length_reverse] at eq h
  have le : Nat.ofDigits 10 (Nat.digits 10 x) ≤ Nat.ofDigits 10 (Nat.digits 10 y) := by
    apply digits_mono _ _ eq
    intro j hj
    have l := h ((Nat.digits 10 x).length-1-j) (by omega)
    rw [List.getD_eq_getElem _ _ (by rw [List.length_reverse];omega),
      List.getD_eq_getElem _ _ (by rw [List.length_reverse];omega),
      List.getElem_reverse,List.getElem_reverse] at l
    rw [List.getD_eq_getElem _ _ hj,List.getD_eq_getElem _ _ (by omega)]
    simpa only [show (Nat.digits 10 x).length-1-((Nat.digits 10 x).length-1-j)=j by omega,
      show (Nat.digits 10 y).length-1-((Nat.digits 10 x).length-1-j)=j by omega] using l
  simpa only [Nat.ofDigits_digits] using le

def Ends (m x : ℕ) : Prop := ∃ s, s+(word m).length = (word x).length ∧
    ∀ j < (word m).length, (word x).getD (s+j) 0 = (word m).getD j 0

def Carries (m x : ℕ) : Prop := (∃ k, a (k+1) = x) ∧ Ends m x

def Canonical (k s : ℕ) : Prop :=
  ∀ j < s, (cut k+j)%2 ≠ 0 → atW k j = if j = 0 then 1 else 0

theorem normalize {m k s : ℕ} (late : 3 ≤ k)
    (least : ∀ x, Carries m x → a (k+1) ≤ x)
    (len : s+(word m).length = (W k).length)
    (tail : ∀ j < (word m).length, atW k (s+j) = (word m).getD j 0) :
    Canonical k s := by
  let f := fun j => if j < s ∧ (cut k+j)%2 ≠ 0 then (if j = 0 then 1 else 0) else atW k j
  have hpos : atW k 0 ≠ 0 := lead (step k).1.1
  have smaller (j) : f j ≤ atW k j := by
    unfold f
    split
    · split
      · subst j; omega
      · omega
    · omega
  have ok : Supports 0 f := by
    refine ⟨fun j => (smaller j).trans_lt (word_bound _ _),?_⟩
    intro _
    unfold f
    split
    · simp
    · exact hpos
  have lpos : 0 < (W k).length := headsize (step k).1.1
  obtain ⟨x,hx,lx,ex⟩ := large_word _ ok ((W k).length-1)
  rw [Nat.sub_add_cancel lpos] at lx ex
  have le : x ≤ a (k+1) := by
    apply word_mono lx
    rw [lx]
    intro j hj
    rw [ex _ hj]
    exact smaller j
  have lt := strict_cap late
  have fits : Fits (stream k) x := by
    have hsim : SelfSimilar (stream k) := (good k).1.2.2
    apply (slot_iff hsim (show (word x).length < cut k by omega)).mpr
    have curr := (slot_iff hsim (m:=a (k+1)) lt).mp (step k).1.2.2
    constructor
    · rw [lx]
      intro j hj p
      rw [ex _ hj]
      have hh : (cut k+j)%2 = 0 := p
      exact (show f j = atW k j from if_neg (fun u => u.2 hh)).trans (curr.1 j hj p)
    · rw [lx]
      exact curr.2
  obtain ⟨_|i,hi,e⟩ := hit hx fits le
  · omega
  have cc : Carries m x := by
    refine ⟨⟨i,e⟩,s,len.trans lx.symm,?_⟩
    intro j hj
    rw [ex _ (by omega)]
    exact (show f (s+j) = atW k (s+j) from if_neg (by omega)).trans (tail j hj)
  have same : x = a (k+1) := le.antisymm (least x cc)
  intro j hj h
  have q := ex j (by omega)
  rw [same] at q
  exact q.trans (if_pos ⟨hj,h⟩)
end
end Suffix303
#print axioms Suffix303.normalize

namespace Suffix303

/-- Least-value witnesses exist within the quadratic bound. -/
theorem least_suffix {m : ℕ} (hm : 0 < m) (big : cut 3 < (word m).length)
    (missing : ∀ i : ℕ, 1 ≤ i → a i ≠ m) :
    ∃ k ≥ 3, ∃ s > 0, s ≤ 20*(((word m).length+1)/2)^2+1 ∧
      s+(word m).length = (W k).length ∧
      (∀ j < (word m).length, atW k (s+j) = (word m).getD j 0) ∧
      Canonical k s ∧ (∀ x, Carries m x → a (k+1) ≤ x) := by
  obtain ⟨i,o,ho,hi,e⟩ := short_suffix _ (headsize hm) _ (word_bound m)
  have c : Carries m (a (i+1)) := ⟨⟨i,rfl⟩,o,hi,e⟩
  have ex : ∃ x, Carries m x := ⟨_,c⟩
  classical
  obtain ⟨⟨k,hk⟩,s,len,tail⟩ := Nat.find_spec ex
  rw [←hk] at len tail
  change s + (word m).length = (W k).length at len
  have later : 3 ≤ k := by
    by_contra! small
    have u := mono.monotone (show k+1 ≤ 3 by omega)
    rw [add] at u
    omega
  have minv (x : ℕ) (hx : Carries m x) : a (k+1) ≤ x := by
    rw [hk]
    exact Nat.find_min' ex hx
  have bound : (W k).length ≤ (W i).length := by
    by_contra! lt
    exact (minv _ c).not_gt (shorter lt)
  have positive : 0 < s := by
    by_contra! hs
    have eq : word m = W k := by
      apply List.ext_getElem (by omega)
      intro j hj hj'
      have et := tail j hj
      rw [show s+j=j by omega] at et
      rw [←List.getD_eq_getElem _ 0 hj,←List.getD_eq_getElem _ 0 hj']
      exact et.symm
    have back := congrArg (fun l : List ℕ => Nat.ofDigits 10 l.reverse) eq
    simp only [W,word,List.reverse_reverse,Nat.ofDigits_digits] at back
    exact missing (k+1) (by omega) back.symm
  exact ⟨k,later,s,positive,by omega,len,tail,normalize later minv len tail,minv⟩

theorem proper_head {m x : ℕ} (hm : 0 < m)
    (hw : (word m).length < (word x).length)
    (e : ∀ j < (word m).length, (word x).getD j 0 = (word m).getD j 0)
    (guard : (word x).getD (word m).length 0 ≠ 0)
    {i : ℕ} (hx : a (i+1) = x) :
    ∃ n, 1 ≤ n ∧ a n = m := by
  subst x
  have fit : Fits (stream i) m := by
    apply compatible hw
    · exact fun j hj _ => (e j hj).symm
    · exact fun _ => guard
  exact hit hm fit (shorter hw).le

def Low (k c z s : ℕ) : Prop :=
  0 < s ∧ s ≤ 20*((c+z+1)/2)^2+1 ∧ s+(c+z) = (W k).length ∧
  Canonical k s ∧ atW k s ≠ 0 ∧
  atW k (s+(c-1)) = 1 ∧ ∀ j < z, atW k (s+(c+j)) = 0

end Suffix303
#print axioms Suffix303.least_suffix

namespace Suffix303

/-- A smaller term keeping the designated suffix, with no conditions at all
on the new left context or on the order of occurrence. -/
def Cheaper (k c z s : ℕ) : Prop :=
  ∃ i, a (i+1) < a (k+1) ∧ ∃ o, o+(c+z) = (W i).length ∧
    ∀ j < c+z, atW i (o+j) = atW k (s+j)

/-- Failure supplies a bad representative for every large block width and
every zero padding length. The nonzero free digits are confined to the
small middle block apart from a possible initial 1. -/
theorem obstruction_family (fail : ¬ OMA.R_oeis_a303462_R1.H2) :
    ∃ N, ∀ c ≥ N, ∀ z, ∃ k ≥ 3, ∃ s, Low k c z s ∧ ¬ Cheaper k c z s := by
  unfold OMA.R_oeis_a303462_R1.H2 at fail
  push Not at fail
  obtain ⟨m,hm,miss⟩ := fail
  let d := (word m).length
  have dp : 0 < d := headsize hm
  refine ⟨cut 3+d+2,?_⟩
  intro c hc z
  let f (j : ℕ) := if j < d then (word m).getD j 0 else if j < c then 1 else 0
  have ok : Supports 0 f := by
    constructor
    · intro j
      unfold f
      split
      · exact word_bound _ _
      split <;> decide
    · intro _
      unfold f
      rw [if_pos dp]
      exact lead hm
  obtain ⟨x,hx,lx,ex⟩ := large_word _ ok (c+z-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ c+z)] at lx ex
  have missx : ∀ i : ℕ, 1 ≤ i → a i ≠ x := by
    rintro (_|i) hi he
    · omega
    have pre (j) (hj : j < d) : (word x).getD j 0 = (word m).getD j 0 := by
      rw [ex _ (by omega)]
      exact if_pos hj
    have guard : (word x).getD d 0 ≠ 0 := by
      rw [ex _ (by omega)]
      simp [f,show d < c by omega]
    obtain ⟨n,hn,h⟩ := proper_head hm (show d < (word x).length by omega) pre guard he
    exact miss n hn h
  obtain ⟨k,hk,s,hs,bd,len,e,canon,minv⟩ := least_suffix hx (by omega) missx
  rw [lx] at len e bd
  refine ⟨k,hk,s,⟨hs,bd,len,canon,?_,?_,?_⟩,?_⟩
  · simpa using (e 0 (by omega)).symm ▸ (lead hx)
  · rw [e _ (by omega),ex _ (by omega)]
    simp [f,show ¬c-1 < d by omega,show c-1 < c by omega]
  · intro j hj
    rw [e _ (by omega),ex _ (by omega)]
    simp [f,show ¬c+j < d by omega,show ¬c+j < c by omega]
  · rintro ⟨i,lt,o,lo,h⟩
    apply lt.not_ge
    apply minv
    refine ⟨⟨i,rfl⟩,o,by rw [lx];exact lo,?_⟩
    intro j hj
    rw [lx] at hj
    exact (h j hj).trans (e j hj)

/-- The two scales are existential. In particular the trailing zero run may
be required to dominate the block exponentially. -/
theorem sparse_descent_iff : OMA.R_oeis_a303462_R1.H2 ↔
    ∀ N : ℕ, ∃ c ≥ N, ∃ z ≥ 10^c, ∀ k ≥ 3, ∀ s, Low k c z s → Cheaper k c z s := by
  constructor
  · intro full N
    let c := N+1
    let z := 10^c
    refine ⟨c,by unfold c;omega,z,le_rfl,?_⟩
    intro k _ s low
    obtain ⟨hs,_,len,_,nz,_⟩ := low
    let f (j : ℕ) := atW k (s+j)
    have ok : Supports 0 f := ⟨fun _ => word_bound _ _,fun _ => nz⟩
    obtain ⟨x,hx,lx,e⟩ := large_word _ ok (c+z-1)
    have cp : 1 ≤ c := Nat.succ_pos N
    have cpz : 1 ≤ c+z := cp.trans (Nat.le_add_right _ _)
    rw [Nat.sub_add_cancel cpz] at lx e
    obtain ⟨_|i,hi,he⟩ := full x hx
    · omega
    refine ⟨i,?_,0,?_,?_⟩
    · rw [he]
      exact shorter (show (word x).length < (W k).length by omega)
    · rw [W,he,lx,zero_add]
    · intro j hj
      rw [zero_add,atW,W,he,e _ hj]
  · intro test
    by_contra fail
    obtain ⟨N,h⟩ := obstruction_family fail
    obtain ⟨c,hc,z,_,go⟩ := test N
    obtain ⟨k,hk,s,low,neg⟩ := h c hc z
    exact neg (go k hk s low)
end Suffix303
#print axioms Suffix303.obstruction_family
#print axioms Suffix303.sparse_descent_iff
