import QueueLaw
import BeforeChoice

/-!
# Exact insertion and a uniform pre-decision horizon
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
The finite queue and its extension proof are from @bjquinn's PR 385781.
-/
namespace Sum301.Lookahead
open OMA.S_oeis_a301743 Crossings Inventory

/-- Extending the actual history by at most the current queue length
is equivalent to a fresh positive cut of the queue. -/
def Lag (a : ℕ → ℕ) (n r : ℕ) : Prop :=
  digitStr (sums a) (n-1) = digitStr a n ++ D r

def Cut (r x : ℕ) : Prop :=
  ∃ u, D r = D x ++ u ∧ ∀ v, u ≠ 0::v

theorem common {u v w : List ℕ} (hu : u <+: w) (hv : v <+: w)
    (hlen : u.length ≤ v.length) : u <+: v := by
  rcases List.prefix_or_prefix_of_prefix hu hv with h|h
  · exact h
  · rw [h.eq_of_length (le_antisymm h.length_le hlen)]

theorem raw_before {a : ℕ → ℕ} (hv : Valid a) {n m : ℕ}
    (space : (digitStr a n).length+(D m).length < (digitStr (sums a) (n-1)).length) :
    Before a n m ↔ Window a n m := by
  refine ⟨before_window hv,?_⟩
  rintro ⟨j,d,v,hd,he⟩
  let A := digitStr a n ++ D m ++ [d]
  let S := digitStr (sums a) (n-1)
  have sub : A <+: digitStr a j := ⟨v,by rw [he];simp [A]⟩
  have hA : A.length ≤ S.length := by
    simp only [A,S,List.length_append,List.length_singleton]; omega
  have g : A <+: S := by
    rcases hv.2.2 j (n-1) with h|h
    · exact sub.trans h
    · exact common sub h hA
  obtain ⟨w,hw⟩ := g
  exact ⟨d,w,hd,by change S = _;rw [←hw];simp [A]⟩

theorem necessary {a : ℕ → ℕ} {n r m : ℕ} (lag : Lag a n r)
    (short : (D m).length ≤ (D r).length)
    (ext : ExtendsWith a n m) :
    0 < m ∧ (∀ i < n, a i ≠ m) ∧ Cut r m := by
  obtain ⟨f,hf,hist,hm⟩ := ext
  have he := OMA.R_oeis_a301743_R1.digitStr_congr hist
  have hs : digitStr (sums f) (n-1) = digitStr (sums a) (n-1) :=
    OMA.R_oeis_a301743_R1.digitStr_congr (fun i hi => by
      simp only [sums,hist i (by omega),hist (i+1) (by omega)])
  refine ⟨hm ▸ hf.1 n,fun i hi eq => hi.ne
    (hf.2.1 ((hist i hi).trans (eq.trans hm.symm))),?_⟩
  obtain ⟨d,t,hd,hn⟩ := starts (hf.1 (n+1))
  have comp : digitStr f (n+2) <+: digitStr (sums f) (n-1) ∨
      digitStr (sums f) (n-1) <+: digitStr f (n+2) := hf.2.2 _ _
  unfold Lag at lag
  rw [step f (n+1),step f n,hm,he,hd,hs,lag,List.append_assoc,
    List.prefix_append_right_inj,List.prefix_append_right_inj] at comp
  have hpre : D m <+: D r := by
    rcases comp with h|h
    · exact (List.prefix_append _ _).trans h
    · exact common (List.prefix_append _ _) h short
  obtain ⟨u,hu⟩ := hpre
  refine ⟨u,hu.symm,?_⟩
  intro w hw
  rw [←hu,hw,List.prefix_append_right_inj,List.prefix_append_right_inj] at comp
  apply hn
  rcases comp with ⟨z,h⟩|⟨z,h⟩
  · exact (List.cons.inj h).1
  · exact (List.cons.inj h).1.symm

theorem insertion_iff {a : ℕ → ℕ} (ha : IsLexEarliest a) {n r m : ℕ}
    (hn : 12 ≤ n) (lag : Lag a n r) (short : (D m).length ≤ (D r).length) :
    ExtendsWith a n m ↔ 0 < m ∧ (∀ i < n, a i ≠ m) ∧ Cut r m := by
  refine ⟨necessary lag short,?_⟩
  rintro ⟨hm,fresh,cut⟩
  cases n with
  | zero => omega
  | succ n =>
    exact (actual_queue ha).2 n (by omega) r lag m hm
      (fun i hi => fresh i (by omega)) cut

theorem lag_large {a : ℕ → ℕ} (ha : IsLexEarliest a) {n : ℕ} (hn : 12 ≤ n) :
    ∃ r, Lag a n r ∧ n < r ∧ (∀ i < n, a i < r) := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨r,he,hr,_⟩ := (actual_queue ha).1.2 n (by omega)
    refine ⟨r,he,?_,fun i hi => hr i (by omega)⟩
    have sub : (Finset.range (n+1)).image a ⊆ Finset.Ico 1 r := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Ico.mpr ⟨hv.1 _,hr i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))⟩
    have hc := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ hv.2.1,Finset.card_range,Nat.card_Ico] at hc
    omega

theorem horizon {a : ℕ → ℕ} (ha : IsLexEarliest a) {n k : ℕ}
    (hn : 12 ≤ n) (h : 10^k ≤ n) :
    (digitStr a n).length+k < (digitStr (sums a) (n-1)).length := by
  obtain ⟨r,lag,hr,_⟩ := lag_large ha hn
  have hl : k < (D r).length := by
    simp only [D,List.length_reverse]
    exact (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr (h.trans hr.le)
  unfold Lag at lag
  rw [lag,List.length_append]
  omega

theorem uniform {a : ℕ → ℕ} (ha : IsLexEarliest a) {n k : ℕ}
    (hn : 12 ≤ n) (h : 10^k ≤ n) {m : ℕ} (hm : 0 < m) (hsmall : m < 10^k) :
    (Before a n m ↔ Window a n m) ∧
    (ExtendsWith a n m ↔ (∀ i < n, a i ≠ m) ∧ Before a n m) := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  obtain ⟨r,lag,_,_⟩ := lag_large ha hn
  have hlen : (D m).length ≤ k := by
    simp only [D,List.length_reverse]
    exact (Nat.digits_length_le_iff (by decide : 1<10) _).mpr hsmall
  have sp := horizon ha hn h
  have pre := raw_before hv (m:=m) (lt_of_le_of_lt (Nat.add_le_add_left hlen _) sp)
  unfold Lag at lag
  rw [lag,List.length_append] at sp
  refine ⟨pre,?_⟩
  rw [insertion_iff ha hn (r:=r) lag (by omega)]
  constructor
  · rintro ⟨_,fresh,u,hu,nz⟩
    cases u with
    | nil =>
      have ht := congrArg List.length hu
      rw [List.append_nil] at ht;omega
    | cons d w =>
      refine ⟨fresh,d,w,fun e => nz w (by rw [e]),?_⟩
      rw [lag,hu,List.append_assoc]
  · rintro ⟨fresh,d,w,hd,e⟩
    rw [lag,List.append_assoc] at e
    exact ⟨hm,fresh,d::w,List.append_cancel_left e,by simp [hd]⟩


/-- At a true least gap the queue itself can never be shorter than
the target, even below the uniform horizon. The empty remainder is
allowed. -/
theorem least_gap {a : ℕ → ℕ} (ha : IsLexEarliest a) {n m : ℕ}
    (hn : 12 ≤ n) (hm : 0 < m)
    (cover : ∀ x, 0 < x → x < m → ∃ i < n, a i=x)
    (fresh : ∀ i < n, a i ≠ m) :
    ∃ r, Lag a n r ∧ m ≤ r ∧
      (ExtendsWith a n m ↔ Cut r m) ∧ (a n=m ↔ Cut r m) := by
  obtain ⟨r,lag,hr,large⟩ := lag_large ha hn
  have le : m ≤ r := by
    by_contra! h
    obtain ⟨i,hi,e⟩ := cover r (by omega) h
    exact (large i hi).ne e
  have iff : ExtendsWith a n m ↔ Cut r m :=
    (insertion_iff ha hn lag (len_mono le)).trans
      ⟨fun h => h.2.2,fun h => ⟨hm,fresh,h⟩⟩
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  refine ⟨r,lag,le,iff,⟨fun h => iff.mp ⟨a,hv,fun _ _ => rfl,h⟩,?_⟩⟩
  intro cut
  have hlo : a n ≤ m := by rw [ha n]; exact Nat.sInf_le (iff.mpr cut)
  by_contra ne
  obtain ⟨i,hi,e⟩ := cover _ (hv.1 _) (hlo.lt_of_ne ne)
  exact hi.ne (hv.2.1 e)

end Sum301.Lookahead
