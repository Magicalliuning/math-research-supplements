import LowerDensitySlices

/-!
# Pointwise coverage from least representatives among actual values

Liuning Peng (@Magicalliuning), assisted by OpenAI Codex (GPT-6).
The seed terms belong to the full prefix dictionary. Working in that
dictionary makes the minimum test valid for every actual term.
-/

namespace Sum301.LowerDensitySlices
open OMA.S_oeis_a301743
open OMA.R_oeis_a301743_R1_H2_R1_H2_R1_H2_R2
open Sum301.StuckTransfer Sum301.PrefixDensityClosure Sum301.TermDensityDichotomy
open Sum301.Crossings
open scoped Classical

def AllPref (a : ℕ → ℕ) (x : ℕ) : Prop :=
  ∃ i, D x <+: D (a i)

def HasValue (a : ℕ → ℕ) (x : ℕ) : Prop :=
  x=0 ∨ ∃ i, a i=x

noncomputable def bucket (P : ℕ → Prop) (X q r : ℕ) : Finset ℕ :=
  (Finset.range X).filter fun x => isMinStuck P x ∧ x%q=r

def ThinValues (a : ℕ → ℕ) : Prop :=
  ∀ L : ℕ, ∃ q > 0, ∀ N, ∃ X ≥ N, ∃ r < q,
    L*q*(bucket (HasValue a) X q r).card ≤ X

theorem trunc_all (a : ℕ → ℕ) (x : ℕ) (h : AllPref a x) : AllPref a (x/10) := by
  by_cases hz : x = 0
  · simpa [hz] using h
  obtain ⟨i,hp⟩ := h
  have hd : Nat.digits 10 x = x%10 :: Nat.digits 10 (x/10) := by
    have he := Nat.digits_add 10 (by decide) (x%10) (x/10) (by omega) (by omega)
    rwa [Nat.mod_add_div] at he
  unfold D at hp
  rw [hd,List.reverse_cons] at hp
  exact ⟨i,(List.prefix_append _ _).trans hp⟩

theorem sub_all (a : ℕ → ℕ) (x : ℕ) (h : HasValue a x) : AllPref a x := by
  rcases h with rfl|⟨i,rfl⟩
  · exact ⟨0,by simp [D]⟩
  · exact ⟨i,⟨[],by simp⟩⟩

/-- All sufficiently large prefixes have a post-seed witness. -/
theorem large_post (a : ℕ → ℕ) {x : ℕ} (h : AllPref a x)
    (big : (Finset.range 12).sup a < x) : postSeedPref a x := by
  obtain ⟨i,w,e⟩ := h
  have hi : 12 ≤ i := by
    by_contra! he
    have bound := Finset.le_sup (f:=a) (Finset.mem_range.mpr he)
    have eq := congrArg V e
    rw [concat,eval_digits,eval_digits] at eq
    have := Nat.le_mul_of_pos_left x (by positivity : 0 < 10^w.length)
    omega
  exact ⟨i,hi,w,e⟩

theorem dense_all {a : ℕ → ℕ} {c : ℕ}
    (hd : ∀ n, 10^n ≤ c*(prefSet (postSeedPref a) n).card) (n : ℕ) :
    10^n ≤ c*(prefSet (AllPref a) n).card := by
  refine (hd n).trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro x hx
  obtain ⟨hl,i,_,e⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hl,i,e⟩

theorem bucket_eq (P : ℕ → Prop) (n q r : ℕ) :
    let A := fun j : ℕ => (Finset.range (10^j)).filter P
    let S := fun j : ℕ => (A j).filter fun x => ∃ d, 10^d ≤ x ∧ x < 10^(d+1) ∧
      ∀ y < x, y%10^d = x%10^d → ¬ P y
    bucket P (10^n) q r = (S n).filter fun x => x%q=r := by
  intro A S
  ext x
  simp only [bucket,S,A,Finset.mem_filter]
  unfold isMinStuck
  constructor
  · rintro ⟨h,⟨d,hp,hd⟩,hr⟩
    exact ⟨⟨⟨h,hp⟩,d,hd⟩,hr⟩
  · rintro ⟨⟨⟨h,hp⟩,d,hd⟩,hr⟩
    exact ⟨h,⟨d,hp,hd⟩,hr⟩

/-- A prefix minimum which is not a value costs either a seed exception
or one full branching deficit. No residue multiplier is required. -/
theorem compare_buckets {a : ℕ → ℕ} (ha : IsLexEarliest a) (n q r : ℕ) :
    (bucket (AllPref a) (10^n) q r).card ≤
    (bucket (HasValue a) (10^n) q r).card +
      (rightDef (AllPref a) n).card + ((Finset.range 12).sup a + 1) := by
  let B := (Finset.range 12).sup a
  have sub : bucket (AllPref a) (10^n) q r ⊆
      bucket (HasValue a) (10^n) q r ∪ rightDef (AllPref a) n ∪ Finset.range (B+1) := by
    intro x hx
    simp only [bucket,Finset.mem_filter] at hx
    unfold isMinStuck at hx
    obtain ⟨hl,⟨d,hp,lo,hi,no⟩,he⟩ := hx
    by_cases small : x ≤ B
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
    apply Finset.mem_union_left
    by_cases present : HasValue a x
    · apply Finset.mem_union_left
      simp only [bucket,Finset.mem_filter]
      unfold isMinStuck
      exact ⟨hl,⟨d,present,lo,hi,fun y hy h hP => no y hy h (sub_all a _ hP)⟩,he⟩
    apply Finset.mem_union_right
    simp only [rightDef,prefSet,Finset.mem_filter]
    refine ⟨⟨hl,hp⟩,1,by decide,?_⟩
    intro ext
    have hpost := large_post a ext (show B < 10*x+1 by omega)
    exact present (Or.inr (guarded_nz_ext_implies_mem_range ha
      (show 0<x by omega) (by decide : 1≤1) (by decide) hpost))
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_range _).le))

theorem lower_at_powers {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hd : Dense a) {m : ℕ} (hm : 0 < m) (miss : ∀ i, a i ≠ m) :
    ∃ C > 0, ∀ q > 0, ∃ N, ∀ n ≥ N, ∀ r < q,
      10^n < C*q*(bucket (HasValue a) (10^n) q r).card := by
  obtain ⟨c,hc,den⟩ := hd
  let B := (Finset.range 12).sup a
  let p := (10*m+1)*10^B
  let k := p+1
  have hp : p < 10^k := (Nat.lt_succ_self _).trans (Nat.lt_pow_self (by decide : 1<10))
  have hole : ¬ AllPref a p := by
    intro h
    have big : B < p := (Nat.lt_pow_self (by decide : 1<10)).trans_le
      (Nat.le_mul_of_pos_left _ (by omega : 0<10*m+1))
    have hpref := large_post a h big
    exact missing_term_forbids_cone_prefix ha hm miss (by decide : 1≤1) (by decide)
      (by positivity : 0<10^B) (by rw [Nat.add_zero];exact hpref)
  have d := dense_all den
  have h0 := sub_all a 0 (Or.inl rfl)
  have grow := pos_density_implies_eventual_growth_windows (AllPref a) (trunc_all a) h0 d
  let F := c*(20*10^k*10^k)
  have hf : 0 < F := by unfold F;positivity
  refine ⟨2*F,by positivity,?_⟩
  intro q hq
  obtain ⟨M,hM⟩ := uniform_obstruction (AllPref a) (trunc_all a) k p
    (by unfold k;omega) hp hole grow q hq
  obtain ⟨N,hN⟩ := Sum301.PrefixTreeKraft.unconditional_R_vanishing_pow10
    (AllPref a) (trunc_all a) (4*(F*q))
  refine ⟨M+N+4*(F*q)*(B+1),?_⟩
  intro n hn r hr
  have base : 10^n < F*q*(bucket (AllPref a) (10^n) q r).card := by
    rw [bucket_eq]
    unfold F
    rw [Nat.mul_assoc (c*(20*10^k*10^k)),Nat.mul_assoc c,←Nat.mul_assoc (20*10^k*10^k)]
    exact (d n).trans_lt (Nat.mul_lt_mul_of_pos_left (hM n (by omega) r hr) hc)
  have cmp := Nat.mul_le_mul_left (F*q) (compare_buckets ha n q r)
  rw [Nat.mul_add,Nat.mul_add] at cmp
  have few := hN n (by omega)
  rw [Nat.mul_assoc 4] at few
  have early : 4*(F*q)*(B+1) < 10^n :=
    lt_of_le_of_lt (by omega : 4*(F*q)*(B+1) ≤ n) (Nat.lt_pow_self (by decide))
  rw [Nat.mul_assoc 4] at early
  rw [Nat.mul_assoc 2 F q,Nat.mul_assoc 2]
  unfold B at *
  omega

theorem lower_at_all_cutoffs {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hd : Dense a) {m : ℕ} (hm : 0 < m) (miss : ∀ i, a i ≠ m) :
    ∃ C > 0, ∀ q > 0, ∃ N, ∀ X ≥ N, ∀ r < q,
      X < C*q*(bucket (HasValue a) X q r).card := by
  obtain ⟨C,hC,h⟩ := lower_at_powers ha hd hm miss
  refine ⟨10*C,by positivity,?_⟩
  intro q hq
  obtain ⟨N,hN⟩ := h q hq
  refine ⟨10^N,?_⟩
  intro X hx r hr
  have pos : 0 < X := lt_of_lt_of_le (by positivity) hx
  let n := Nat.log 10 X
  have hh : 10^n ≤ X ∧ X < 10^(n+1) := (Nat.log_eq_iff (.inr ⟨by decide,pos.ne'⟩)).mp rfl
  have hn : N ≤ n := by
    by_contra! hlt
    exact hh.2.not_ge ((Nat.pow_le_pow_right (by decide : 0<10) hlt).trans hx)
  have sub : bucket (HasValue a) (10^n) q r ⊆ bucket (HasValue a) X q r := by
    intro y hy
    simp only [bucket,Finset.mem_filter,Finset.mem_range] at hy ⊢
    exact ⟨hy.1.trans_le hh.1,hy.2⟩
  have high := (hN n hn r hr).trans_le (Nat.mul_le_mul_left _ (Finset.card_le_card sub))
  rw [Nat.mul_assoc 10 C q,Nat.mul_assoc 10]
  exact hh.2.trans (by rw [pow_succ'];exact Nat.mul_lt_mul_of_pos_left high (by decide))

theorem values_iff {a : ℕ → ℕ} (ha : IsLexEarliest a) (hd : Dense a) :
    (∀ m, 0 < m → ∃ i, a i=m) ↔ ThinValues a := by
  constructor
  · intro onto L
    refine ⟨1,by decide,fun N => ⟨N,le_rfl,0,by decide,?_⟩⟩
    have all (x : ℕ) : HasValue a x := (Nat.eq_zero_or_pos x).imp_right (onto x)
    have empty : bucket (HasValue a) N 1 0 = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      simp only [bucket,Finset.mem_filter] at hx
      unfold isMinStuck at hx
      obtain ⟨_,⟨d,_,lo,_,no⟩,_⟩ := hx
      exact no _ ((Nat.mod_lt _ (by positivity)).trans_le lo) (Nat.mod_mod _ _) (all _)
    simp [empty]
  · intro h m hm
    by_contra! miss
    obtain ⟨C,_,high⟩ := lower_at_all_cutoffs ha hd hm miss
    obtain ⟨q,hq,low⟩ := h C
    obtain ⟨N,hN⟩ := high q hq
    obtain ⟨X,hx,r,hr,small⟩ := low N
    exact (hN X hx r hr).not_ge small

end Sum301.LowerDensitySlices
