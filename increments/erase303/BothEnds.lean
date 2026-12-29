import Rows
/-!
# Both endpoint parities are compulsory in a counterexample

Liuning Peng (Magicalliuning), with OpenAI Codex.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section

/-- Keep an interior block ending just before a nonzero guard, with the same
absolute end parity as at the source. A missing number is the phase lock. -/
theorem keep_end {m k o t : ℕ} (hm : 0 < m)
    (missing : ∀ i : ℕ, 1 ≤ i → a i ≠ m)
    (room' : (word m).length < o)
    (lt : o+t < (W k).length) (guard : (W k).getD (o+t) 0 ≠ 0) :
    ∃ i < k, (W i).length = o+t ∧ cut i%2 = cut k%2 ∧
      ∀ j < t, (W i).getD (o+j) 0 = (W k).getD (o+j) 0 := by
  let g (j : ℕ) := if j < (word m).length then (word m).getD j 0
    else if j = (word m).length then 1 else (W k).getD j 0
  have hg (j : ℕ) : g j < 10 := by
    unfold g
    split
    · exact word_bound _ _
    split
    · decide
    exact word_bound _ _
  obtain ⟨i,hi,free⟩ := locked hm missing (by omega) lt (fun _ => guard)
    g hg (fun j hj => if_pos hj) (by simp [g])
  classical
  simp only [Row,Finset.mem_filter,Finset.mem_range] at hi
  obtain ⟨ik,li,pi,forced⟩ := hi
  refine ⟨i,ik,li,pi,?_⟩
  intro j hj
  by_cases h : (cut k+(o+j))%2 = 0
  · exact forced _ (by omega) h
  · rw [free _ (by omega) h]
    unfold g
    rw [if_neg (by omega), if_neg (by omega)]

/-- For any prescribed parity, any finite digit string is a suffix of a
single arbitrarily late term ending at a cut of that parity, if H2 fails. -/
theorem both_ends (fail : ¬ OMA.R_oeis_a303462_R1.H2)
    (p : ℕ) (hp : p < 2) (f : ℕ → ℕ) (hf : ∀ j, f j < 10) (t B : ℕ) :
    ∃ i ≥ B, cut (i+1)%2 = p ∧ ∃ s, s+t = (W i).length ∧
      ∀ j < t, (W i).getD (s+j) 0 = f j := by
  unfold OMA.R_oeis_a303462_R1.H2 at fail
  push Not at fail
  obtain ⟨m,hm,missing⟩ := fail
  let a := 2*t+1
  let g (j : ℕ) := if j < t then f j else if j < a then 1
    else if j < a+t then f (j-a) else 1
  have hg (j : ℕ) : g j < 10 := by
    unfold g
    split
    · exact hf _
    split
    · decide
    split
    · exact hf _
    decide
  let L := a+t+1
  obtain ⟨K,hK⟩ := wide (L+(word m).length+cut B)
  obtain ⟨k,hk,o,ho,e⟩ := every_suffix L g hg K
  have far := hK k hk
  have pick : ∃ u, (u = 0 ∨ u = a) ∧ (cut k+(o+u+t))%2 = p := by
    by_cases eq : (cut k+(o+t))%2 = p
    · exact ⟨0,.inl rfl,by simpa using eq⟩
    · exact ⟨a,.inr rfl,by unfold a;omega⟩
  obtain ⟨u,hu,par⟩ := pick
  have le : u ≤ a := by omega
  have short : o+u+t < (W k).length := by unfold L at ho;omega
  have guard : (W k).getD (o+u+t) 0 ≠ 0 := by
    rw [Nat.add_assoc,e _ (by unfold L;omega)]
    rcases hu with rfl|rfl
    · simp [g,show t < a by unfold a;omega]
    · simp [g,show ¬a+t < t by omega,show ¬a+t < a by omega]
  obtain ⟨i,_,hi,pc,keep⟩ := keep_end hm missing (by omega) short guard
  have ib : B ≤ i := by
    by_contra! h
    have hiB := mono.monotone (show i+1 ≤ B by omega)
    rw [add] at hiB
    omega
  refine ⟨i,ib,by rw [add,hi];omega,o+u,hi.symm,?_⟩
  intro j hj
  rw [keep _ hj,Nat.add_assoc,e _ (by unfold L;omega)]
  rcases hu with rfl|rfl
  · simp [g,hj]
  · simp [g,hj,show ¬a+j < t by unfold a;omega,show ¬a+j < a by omega]

theorem copy_even (x : ℕ) : D (2*x) = D x := by
  have h : 2*x < cut (2*x+1) := lt_of_lt_of_le (by omega) (longer_tape _)
  rw [←stable h, ←stable (show x < cut (2*x+1) by omega)]
  exact (good (2*x+1)).1.2.2 x h

def Back (p : ℕ) : Prop :=
  ∀ f : ℕ → ℕ, (∀ j, f j < 10) → ∀ t B : ℕ,
    ∃ k ≥ B, cut k%2 = p ∧ ∃ u, u+t = headAt k ∧ ∀ j < t, D (u+j) = f j

/-- Just one permanently absent backward window, for either specified
parity, suffices for the full permutation conclusion. -/
theorem backward (p : ℕ) (hp : p < 2) (miss : ¬ Back p) : OMA.S_oeis_a303462.Target := by
  apply OMA.R_oeis_a303462_R1.main OMA.solution
  by_contra fail
  apply miss
  intro f hf t B
  obtain ⟨i,hi,par,s,sz,e⟩ := both_ends fail p hp (fun j => f (j/2))
    (fun _ => hf _) (2*t) B
  have bound := add i
  have loc : 2*(headAt (i+1)-t) = cut i+s+p := by unfold headAt;omega
  refine ⟨i+1,by omega,par,headAt (i+1)-t,by unfold headAt;omega,?_⟩
  intro j hj
  rw [←copy_even, mul_add,loc,show cut i+s+p+2*j = cut i+(s+(p+2*j)) by omega,
      digit _ _ (by omega),e _ (by omega),show (p+2*j)/2 = j by omega]
end
end Suffix303
#print axioms Suffix303.both_ends
#print axioms Suffix303.backward
