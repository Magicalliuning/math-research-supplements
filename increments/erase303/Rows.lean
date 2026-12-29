import Growth
/-!
# The inventory before a longer choice

Liuning Peng (Magicalliuning), with OpenAI Codex.
Every missing word forces many earlier completions with the *same* phase
at each sufficiently long legal truncation of a real greedy term.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section

/-- Forced matches at the current cut, with the guard read from the longer term. -/
theorem compatible {k m : ℕ} (len : (word m).length < (W k).length)
    (agree : ∀ j < (word m).length, (cut k+j)%2 = 0 →
      (word m).getD j 0 = (W k).getD j 0)
    (guard : (cut k + (word m).length)%2 = 0 →
      (W k).getD (word m).length 0 ≠ 0) :
    Fits (stream k) m := by
  have lim := cap k
  have small : (word m).length ≤ cut k := by omega
  have full : SelfSimilar (stream k ++ W k) := (step k).1.2.2.1
  have val (j : ℕ) (hj : cut k+j < 2*cut k) (jt : j < (W k).length)
      (he : (cut k+j)%2 = 0) :
      (W k).getD j 0 = (stream k).getD ((cut k+j)/2) 0 := by
    have e := full ((cut k+j)/2) (by rw [List.length_append];change _ < cut k + _;omega)
    rw [show 2*((cut k+j)/2) = cut k+j by omega,
      List.getD_append_right _ _ _ _ (by change cut k ≤ cut k+j;omega),
      List.getD_append _ _ _ _ (by change (cut k+j)/2 < cut k;omega)] at e
    simpa only [cut, Nat.add_sub_cancel_left] using e
  constructor
  · intro i hi
    rw [List.length_append] at hi
    change 2*i < cut k+_ at hi
    rw [List.getD_append _ _ _ i (by change i < cut k;omega)]
    by_cases h : 2*i < cut k
    · rw [List.getD_append _ _ _ _ h]
      exact (good k).1.2.2 i h
    · rw [List.getD_append_right _ _ _ _ (show cut k ≤ 2*i by omega)]
      change (word m).getD (2*i-cut k) 0 = _
      rw [agree _ (by omega) (by omega),val _ (by omega) (by omega) (by omega),
        show (cut k+(2*i-cut k))/2=i by omega]
  · unfold Erasure.next
    split
    · rename_i h
      rw [List.length_append] at h ⊢
      change 0 < cut k+_ ∧ (cut k+_)%2 = 0 at h
      have g := guard h.2
      -- Equality at the old length is the unique self-referential guard.
      by_cases strict : (word m).length < cut k
      · rw [List.getD_append _ _ _ _ (by change (cut k+_)/2 < cut k;omega)]
        rw [val _ (by omega) len h.2] at g
        exact g
      · rw [List.getD_append_right _ _ _ _ (by change cut k ≤ (cut k+_)/2;omega)]
        have pos : 0 < m := by
          by_contra! hz
          have : (word m).length = 0 := by simp [word,show m = 0 by omega]
          omega
        rw [show ((stream k).length+(word m).length)/2-(stream k).length = 0 by
          change (cut k+_)/2-cut k=0;omega]
        exact lead pos
    · decide

def Row (k r : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range k).filter fun i => (W i).length = r ∧ cut i%2 = cut k%2 ∧
    ∀ j < r, (cut k+j)%2 = 0 → (W i).getD j 0 = (W k).getD j 0

/-- In a counterexample, match any missing word on the free lane and put
a nonzero guard just after it. All those words must be owned by this phase. -/
theorem locked {m k r : ℕ} (hm : 0 < m) (missing : ∀ i : ℕ, 1 ≤ i → a i ≠ m)
    (long : (word m).length < r) (short : r < (W k).length)
    (guard : (cut k+r)%2 = 0 → (W k).getD r 0 ≠ 0)
    (g : ℕ → ℕ) (hg : ∀ j, g j < 10)
    (pre : ∀ j < (word m).length, g j = (word m).getD j 0)
    (nz : g (word m).length ≠ 0) :
    ∃ i ∈ Row k r, ∀ j < r, (cut k+j)%2 ≠ 0 → (W i).getD j 0 = g j := by
  let f j := if (cut k+j)%2 = 0 then (W k).getD j 0 else g j
  have hs : Supports 0 f := by
    constructor
    · intro j
      unfold f
      split
      · exact word_bound _ _
      · exact hg _
    · intro _
      unfold f
      split
      · exact lead (step k).1.1
      · rw [pre 0 (headsize hm)]
        exact lead hm
  obtain ⟨x,hx,lx,wx⟩ := large_word _ hs (r-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at lx wx
  have hf : Fits (stream k) x := by
    apply compatible (k:=k) (by omega)
    · rw [lx]
      intro j hj e
      rw [wx j hj]
      exact if_pos e
    · rwa [lx]
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (earlier hx hf
    (shorter (show (word x).length < (W k).length by omega)))
  have ik := hi
  rw [terms_length] at ik
  have aw : W i = word x := by
    have e := terms_getD_eq_a (n:=i+1) (N:=k) (by omega) (by omega)
    rw [Nat.add_sub_cancel,List.getD_eq_getElem _ _ hi,he] at e
    rw [W, ←e]
  have li : (W i).length = r := by rwa [aw]
  have free (j) (hj : j < r) (e : (cut k+j)%2 ≠ 0) : (W i).getD j 0 = g j := by
    rw [aw,wx j hj]
    exact if_neg e
  refine ⟨i,?_,free⟩
  classical
  simp only [Row,Finset.mem_filter,Finset.mem_range]
  refine ⟨ik,li,?_,?_⟩
  · by_contra opp
    have len : (word m).length < (W i).length := by omega
    have fit : Fits (stream i) m := by
      apply compatible len
      · intro j hj p
        rw [free _ (by omega) (by omega),pre _ hj]
      · intro h
        rw [free _ long (by omega)]
        exact nz
    obtain ⟨u,hu,e⟩ := hit hm fit (shorter len).le
    exact missing u hu e
  · intro j hj p
    rw [aw,wx j hj]
    exact if_pos p
end
end Suffix303
#print axioms Suffix303.locked

namespace Suffix303
/-- Quantitative form. The digits after a fixed missing word and its guard
are unconstrained on the free lane, even though the inventory is shared. -/
theorem row_lower {m k r q : ℕ} (hm : 0 < m)
    (missing : ∀ i : ℕ, 1 ≤ i → a i ≠ m)
    (room' : (word m).length+1+2*q ≤ r) (short : r < (W k).length)
    (guard : (cut k+r)%2 = 0 → (W k).getD r 0 ≠ 0) :
    10^q ≤ (Row k r).card := by
  let z := r-2*q+(cut k+r+1)%2
  let v (t : Fin q) := z+2*t.val
  let g (f : Fin q → Fin 10) (j : ℕ) :=
    if j < (word m).length then (word m).getD j 0 else
    if j < z then 1 else
    if h : (j-z)/2 < q then (f ⟨(j-z)/2,h⟩).val else 1
  have ex (f : Fin q → Fin 10) : ∃ i : ↥(Row k r),
      ∀ t : Fin q, (W i.val).getD (v t) 0 = (f t).val := by
    have hg (j) : g f j < 10 := by
      unfold g
      split
      · exact word_bound _ _
      split
      · decide
      split
      · exact Fin.isLt _
      · decide
    have hz : (word m).length < z := by unfold z;omega
    obtain ⟨i,hi,e⟩ := locked hm missing (by omega) short guard (g f) hg
      (fun j hj => if_pos hj) (by simp [g,hz])
    refine ⟨⟨i,hi⟩,?_⟩
    intro t
    have hv : v t < r := by unfold v z;omega
    have hp : (cut k+v t)%2 ≠ 0 := by unfold v z;omega
    change (W i).getD (v t) 0 = _
    rw [e _ hv hp]
    unfold g v
    rw [if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left]
    simp [t.isLt]
  choose owner digits using ex
  have hinj : Function.Injective owner := by
    intro f g' he
    funext t
    apply Fin.ext
    rw [←digits f t,←digits g' t,he]
  simpa using Fintype.card_le_of_injective owner hinj

/-- One sequence of legally truncated rows of vanishing relative size suffices
for all targets. The denominator uses only floor(r/2) free decimal places. -/
theorem sparse_suffices
    (thin : ∀ b : ℕ, ∃ k r : ℕ, 2*b ≤ r ∧ r < (W k).length ∧
      ((cut k+r)%2 = 0 → (W k).getD r 0 ≠ 0) ∧
      (Row k r).card * 10^b < 10^(r/2)) :
    OMA.S_oeis_a303462.Target := by
  apply OMA.R_oeis_a303462_R1.main OMA.solution
  intro m hm
  by_contra! hn
  let b := ((word m).length+2)/2
  obtain ⟨k,r,hr,lt,g,low⟩ := thin b
  let q := r/2-b
  have enough : (word m).length+1+2*q ≤ r := by unfold q b;unfold b at hr;omega
  have h := Nat.mul_le_mul_right (10^b) (row_lower hm hn enough lt g)
  rw [←pow_add,show q+b=r/2 by unfold q;omega] at h
  exact low.not_ge h
end Suffix303
#print axioms Suffix303.row_lower
#print axioms Suffix303.sparse_suffices
