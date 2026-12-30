import PeriodicHeads

/-!
# Simultaneous terminal windows and pairs of consecutive term lengths

Liuning Peng (@Magicalliuning), with OpenAI Codex.
The comparison uses the phase-preserving inventory lemma of Rows.lean.
-/

open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303.Heads
noncomputable section

/-- Term starts with phase p and ends at a cut of phase q. Its final
2t digits are the selected word, including any leading zeros. -/
def Ending (p q t r : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ i, cut i % 2 = p ∧ cut (i+1) % 2 = q ∧ (W i).length = r ∧
    ∃ o, o+2*t = r ∧ ∀ j < 2*t, (W i).getD (o+j) 0 = f j

private theorem tape_copy (x : ℕ) : D (2*x) = D x := by
  have h : 2*x < cut (2*x+1) := lt_of_lt_of_le (by omega) (longer_tape _)
  rw [←stable h, ←stable (show x < cut (2*x+1) by omega)]
  exact (good (2*x+1)).1.2.2 x h

/-- Read a prescribed terminal block on the copied lane. A guard
allows either end parity. -/
theorem cut_pair {m p t s : ℕ} (hm : 0 < m)
    (missing : ∀ i, 1 ≤ i → a i ≠ m)
    {u : ℕ → ℕ} (late : Late p (t+1) s u) (guard : u t ≠ 0)
    (room : (word m).length+2 ≤ s)
    {q : ℕ} (hq : q < 2)
    (f : ℕ → ℕ) (hf : ∀ j, f j < 10) (copy : ∀ j < t, f (q+2*j) = u j) :
    Ending p q t (2*(s+t)+p-q) f := by
  let o := 2*s+p-q
  let r := o+2*t
  have len : r=2*(s+t)+p-q := by unfold r o;omega
  have gap : (word m).length < o := by unfold o;omega
  obtain ⟨K,hK⟩ := wide r
  obtain ⟨k,hk,ph,win⟩ := late K
  have small := hK k hk
  have pair : cut k+o+q=2*(headAt k+s) := by unfold headAt o;omega
  have post : (cut k+r)%2=q := by unfold r;omega
  have good : (cut k+r)%2=0 → (W k).getD r 0 ≠ 0 := by
    intro even
    have z : cut k+r=2*(headAt k+s+t) := by unfold r;omega
    rw [←digit k r small,z,tape_copy,win t (by omega)]
    exact guard
  let g := fun j => if j < (word m).length then (word m).getD j 0
    else if j < o then 1 else f (j-o)
  have dg : ∀ j, g j < 10 := by
    intro j
    unfold g
    split
    · exact word_bound _ _
    split
    · decide
    · exact hf _
  obtain ⟨i,mem,free⟩ := locked hm missing (by unfold r;omega) small good
    g dg (fun j hj => if_pos hj) (by simp [g,gap])
  classical
  simp only [Row,Finset.mem_filter,Finset.mem_range] at mem
  obtain ⟨_,li,pi,forced⟩ := mem
  refine ⟨i,pi.trans ph,by rw [add,li];omega,li.trans len,o,len,?_⟩
  intro j hj
  by_cases e : (cut k+(o+j))%2=0
  · have pos : j=q+2*(j/2) := by omega
    have ix : cut k+(o+j)=2*(headAt k+s+j/2) := by omega
    rw [forced _ (by unfold r;omega) e,←digit k _ (by unfold r at small;omega),
      ix,tape_copy,win _ (by omega),←copy _ (by omega),←pos]
  · rw [free _ (by unfold r;omega) e]
    unfold g
    rw [if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left]

/-- Every prescribed t-digit projected word u admits a progression of
paired lengths. All free completions at the terminal 2t positions are
available at every pair. The phase p and step 2P work simultaneously for
all u. Terms with q=0 are one digit longer than those with q=1. -/
def Paired (p P t L : ℕ) : Prop :=
  ∀ u : ℕ → ℕ, (∀ j, u j < 10) →
    ∃ b, L ≤ b ∧ b ≤ radius (t+1)+P*L ∧
      ∀ n q : ℕ, q < 2 →
        ∀ f : ℕ → ℕ, (∀ j, f j < 10) → (∀ j < t, f (q+2*j) = u j) →
          Ending p q t (2*(b+P*n+t)+p-q) f

theorem forced_pairs {m : ℕ} (hm : 0 < m) (missing : ∀ i, 1 ≤ i → a i ≠ m)
    (t : ℕ) :
    ∃ p P : ℕ, p < 2 ∧ 0 < P ∧ P ≤ 32*(t+1)^2 ∧
      ∀ L ≥ (word m).length+2, Paired p P t L := by
  obtain ⟨P,pos,up,cases⟩ := periodic_sweep (show 0 < t+1 by omega)
  obtain ⟨p,hp,sw⟩ : ∃ p < 2, PeriodicSweep p (t+1) P := by
    rcases cases with h|h
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩
  refine ⟨p,P,hp,pos,up,?_⟩
  intro L low u hu
  let v := fun j => if j < t then u j else 1
  have dv (j) : v j < 10 := by
    unfold v
    split
    · exact hu _
    · decide
  obtain ⟨s,cap,at_n⟩ := repeat_at sw v dv
  have l := Nat.le_mul_of_pos_left L pos
  refine ⟨s+P*L,by omega,by omega,?_⟩
  intro n q hq f hf copy
  have rep := at_n (L+n)
  rw [mul_add,←Nat.add_assoc] at rep
  exact cut_pair hm missing rep (by simp [v]) (by omega) hq f hf
    (fun j hj => (copy j hj).trans (if_pos hj).symm)

theorem paired_test
    (test : ∃ t : ℕ, ∀ p P : ℕ, p < 2 → 0 < P → P ≤ 32*(t+1)^2 →
      ∀ B, ∃ L ≥ B, ¬ Paired p P t L) : Target := by
  apply OMA.R_oeis_a303462_R1.main OMA.solution
  intro m hm
  by_contra! miss
  obtain ⟨t,none⟩ := test
  obtain ⟨p,P,hp,pos,up,yes⟩ := forced_pairs hm miss t
  obtain ⟨L,lo,no⟩ := none p P hp pos up ((word m).length+2)
  exact no (yes L lo)
end
end Suffix303.Heads
#print axioms Suffix303.Heads.cut_pair
#print axioms Suffix303.Heads.forced_pairs
#print axioms Suffix303.Heads.paired_test
