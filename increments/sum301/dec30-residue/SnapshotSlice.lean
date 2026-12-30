import ResidueEscape

/-!
# A301743. A finite inventory test using a single arithmetic class
Liuning Peng (@Magicalliuning), assisted by OpenAI Codex (GPT-6).
Question by Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
The finite inventory and the witness clearing the seed follow the
earlier Finite.lean. The new test uses only one selected arithmetic
slice of least representatives and allows a finite branching deficit.
-/
namespace Sum301.SnapshotSlice
open OMA.S_oeis_a301743
open OMA.R_oeis_a301743_R1_H2_R1_H2_R1_H2_R2
open scoped Classical

def Seen (a : ℕ → ℕ) (M x : ℕ) : Prop :=
  ∃ i, 12 ≤ i ∧ i < M ∧ (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse

noncomputable def pool (P : ℕ → Prop) (n : ℕ) :=
  (Finset.range (10^n)).filter P

noncomputable def rare (P : ℕ → Prop) (n q r : ℕ) :=
  ((pool P n).filter fun x => ∃ d, 10^d ≤ x ∧ x < 10^(d+1) ∧
    ∀ y < x, y%10^d = x%10^d → ¬ P y).filter fun x => x%q = r

def Test (P : ℕ → Prop) (n k t q r : ℕ) : Prop :=
  r < q ∧ q ≤ 10^t ∧
  2*(10^(k+t+k)*(pool P n).card) <
    2*(pool P (n+(k+t+k))).card+(pool P n).card ∧
  2*10^k*10^k*10^t*(rare P (n+k+t) q r).card ≤ (pool P (n+k+t)).card

theorem prefix_closed (a : ℕ → ℕ) (M x : ℕ) (h : Seen a M x) : Seen a M (x/10) := by
  by_cases hz : x = 0
  · simpa [hz] using h
  obtain ⟨i,hi,hM,hp⟩ := h
  have hd : Nat.digits 10 x = x%10 :: Nat.digits 10 (x/10) := by
    have he := Nat.digits_add 10 (by decide) (x%10) (x/10) (by omega) (by omega)
    rwa [Nat.mod_add_div] at he
  rw [hd,List.reverse_cons] at hp
  exact ⟨i,hi,hM,(List.prefix_append _ _).trans hp⟩

theorem finite_cover {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {M n k t q r : ℕ} (test : Test (Seen a M) n k t q r)
    {m : ℕ} (hm : 0 < m) (hk : 10*m+1 < 10^k) :
    ∃ i < M, ∃ j < i, a j = m ∧
      ∃ v, (Nat.digits 10 (a i)).reverse = (Nat.digits 10 m).reverse ++ 1::v := by
  obtain ⟨hr,hq,hg,hs⟩ := test
  have hit : Seen a M (10*m+1) := by
    by_contra bad
    exact (priced_window (Seen a M) (prefix_closed a M) n k t _ q r hk bad hq hr hg).not_ge hs
  obtain ⟨i,hi,hM,v,he⟩ := hit
  rw [Nat.add_comm (10*m),Nat.digits_add 10 (by decide) 1 m (by decide)
    (Or.inl (by decide)),List.reverse_cons,List.append_assoc] at he
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  obtain ⟨j,hj,e⟩ := OMA.R_oeis_a301743_R1_H2_R1_H2_R1.guarded_cut ha hv hi hm
    (d:=1) (by decide) (u:=v) he.symm
  exact ⟨i,hM,j,hj,e,v,he.symm⟩

theorem all_at_once {a : ℕ → ℕ} (onto : ∀ m, 0 < m → ∃ i, a i=m) (W : ℕ) :
    ∃ M, ∀ x < 10^W, Seen a M x := by
  let j := (Finset.range 12).sup a
  have hj : j < 10^j := Nat.lt_pow_self (by decide)
  have hits (x : ℕ) : ∃ i, 12 ≤ i ∧
      (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse := by
    by_cases hx : x = 0
    · exact ⟨12,le_rfl,by simp [hx]⟩
    have hp : 0 < x := by omega
    obtain ⟨i,hi⟩ := onto (10^j*x) (by positivity)
    have hlarge : 12 ≤ i := by
      by_contra! h
      have hle : a i ≤ j := Finset.le_sup (f:=a) (Finset.mem_range.mpr h)
      have := Nat.le_mul_of_pos_right (10^j) hp
      omega
    have hs := Nat.digits_append_zeroes_append_digits (b:=10) (k:=j) (n:=0) (by decide) hp
    simp only [Nat.digits_zero, List.length_nil, Nat.zero_add, List.nil_append] at hs
    refine ⟨i,hlarge,?_⟩
    rw [hi, ←hs,List.reverse_append]
    exact ⟨_,rfl⟩
  choose f hf using hits
  exact ⟨(Finset.range (10^W)).sup f+1,fun x hx =>
    ⟨f x,(hf x).1,Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_range.mpr hx)),(hf x).2⟩⟩

theorem complete_test {P : ℕ → Prop} {k : ℕ} (all : ∀ x < 10^(k+k), P x) :
    Test P 0 k 0 1 0 := by
  have eq (j : ℕ) (h : j ≤ k+k) : (pool P j).card = 10^j := by
    have whole : pool P j = Finset.range (10^j) :=
      Finset.filter_true_of_mem (fun x hx => all x ((Finset.mem_range.mp hx).trans_le
        (Nat.pow_le_pow_right (by decide) h)))
    rw [whole,Finset.card_range]
  have empty : rare P k 1 0 = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨h,_⟩ := Finset.mem_filter.mp hx
    obtain ⟨h,d,lo,_,no⟩ := Finset.mem_filter.mp h
    have lt := Finset.mem_range.mp (Finset.mem_filter.mp h).1
    have hs := (Nat.mod_lt x (by positivity : 0<10^d)).trans_le lo
    exact no _ hs (Nat.mod_mod x _) (all _ ((hs.trans lt).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))))
  unfold Test
  simp only [Nat.zero_add,Nat.add_zero,empty,Finset.card_empty,Nat.mul_zero,
    eq 0 (Nat.zero_le _),eq (k+k) le_rfl,pow_zero,Nat.mul_one]
  omega

theorem snapshot_iff {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    (Function.Injective a ∧ (∀ i, 0 < a i) ∧ ∀ m, 0 < m → ∃ i, a i=m) ↔
    ∀ k, ∃ M n t q r, Test (Seen a M) n k t q r := by
  constructor
  · intro h k
    obtain ⟨M,hM⟩ := all_at_once h.2.2 (k+k)
    exact ⟨M,0,0,1,0,complete_test hM⟩
  · intro h
    have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
    refine ⟨hv.2.1,hv.1,?_⟩
    intro m hm
    obtain ⟨M,n,t,q,r,ok⟩ := h (10*m+1)
    obtain ⟨_,_,j,_,e,_⟩ := finite_cover ha ok hm (Nat.lt_pow_self (by decide))
    exact ⟨j,e⟩

end Sum301.SnapshotSlice
#print axioms Sum301.SnapshotSlice.prefix_closed
#print axioms Sum301.SnapshotSlice.finite_cover
#print axioms Sum301.SnapshotSlice.all_at_once
#print axioms Sum301.SnapshotSlice.complete_test
#print axioms Sum301.SnapshotSlice.snapshot_iff
