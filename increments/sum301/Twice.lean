import ZeroGaps
import DigitCount

/-!
# Arbitrarily late repetitions of a decimal order in A301743
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
The source question is by Eric Angelini and Jean-Marc Falcoz,
https://oeis.org/A301743.
-/
namespace Sum301.ZeroOrder
open OMA.S_oeis_a301743 Crossings

theorem no_regime {a v : ℕ → ℕ} {r N : ℕ} (H : Regime a v r N) : False := by
  have rows (n : ℕ) : ∃ j l, N+n+1 < j ∧ N ≤ l ∧
      D (a l) <+: D (a j) ∧ Inventory.Proper (a l) (a j) ∧
      digitStr (sums a) (N+n+1) = digitStr a j ++ D (a l) ∧
      (D (a l)).length ≤ (D (sums a (N+n))).length := by
    obtain ⟨l,h,p,lt⟩ := sort_pair H (Nat.le_add_right N n)
    obtain ⟨_,j,hj,hs,hp⟩ := split_pair H (Nat.le_add_right N n) p lt
    have hl : N ≤ l := by unfold Pair at p;omega
    have hw := hp
    obtain ⟨d,u,_,he⟩ := hw
    refine ⟨j,l,hj,hl,⟨_,he.symm⟩,hp,hs,?_⟩
    exact len_mono (by rw [pair_sum p]; exact Nat.le_add_right _ _)
  choose j l hj using rows
  have skips (n : ℕ) : j n + 2 ≤ j (n+1) := by
    obtain ⟨hn,hl,_,hp,he,_⟩ := hj n
    obtain ⟨_,hl',_,hp',he',hw'⟩ := hj (n+1)
    have grow : j n < j (n+1) := by
      by_contra! le
      have h := length_mono a le
      have he1 := congrArg List.length he'
      rw [← Nat.add_assoc N n 1,step (sums a) (N+n+1),he] at he1
      simp only [List.length_append] at he1
      change (D (a (l (n+1)))).length ≤ (D (sums a (N+n+1))).length at hw'
      obtain ⟨d,w,hx,_⟩ := starts (H.valid.1 (l n))
      have pos : 0 < (D (a (l n))).length := by rw [hx,List.length_cons];omega
      omega
    by_contra! gap
    have next : j (n+1) = j n + 1 := by omega
    rw [next] at hp'
    obtain ⟨b,c,p,lt⟩ := sort_pair H (i:=j n) (by omega)
    rcases p with ⟨e1,e2⟩|⟨e1,e2⟩
    · subst b c
      exact high_forbidden H (i:=j n) (by omega) (Or.inl ⟨rfl,rfl⟩) lt hl' hp'
    · subst b c
      exact high_forbidden H (i:=j n) (by omega) (Or.inr ⟨rfl,rfl⟩) lt hl hp
  have lb (n : ℕ) : N+2+2*n ≤ j n := by
    induction n with
    | zero => have h := (hj 0).1;omega
    | succ n ih => have := skips n;omega
  apply no_double H.valid.2.1 (N+2)
  intro n
  have h1 := length_mono a (lb n)
  have h2 := (hj n).2.2.2.2.1
  have h3 := sum_length H.valid.1 (N+n+1)
  have h4 : (digitStr a (N+n+1)).length ≤ (digitStr a (N+n+1+1)).length := length_mono a (Nat.le_succ _)
  rw [h2,List.length_append] at h3
  rw [show N+2+n=N+n+1+1 by omega]
  omega

theorem collisions {a : ℕ → ℕ} {r L : ℕ} (ha : Valid a) (g : Guarded a r)
    (lead : ∀ n ≥ L, (digitStr a (n+1)).length < (digitStr (sums a) n).length)
    (N : ℕ) :
    ∃ i ≥ N, ∃ j > i, ∃ t, Exact (a i) t ∧ Exact (a j) t := by
  choose v hv using fun i => exists_order _ (ha.1 i)
  by_contra! bad
  have un : ∀ i ≥ N, ∀ j ≥ N, v i=v j → i=j := by
    intro i hi j hj e
    rcases lt_trichotomy i j with h|h|h
    · exact (bad i hi j h (v i) (hv i) (by rw [e];exact hv j)).elim
    · exact h
    · exact (bad j hj i h (v j) (hv j) (by rw [←e];exact hv i)).elim
  obtain ⟨K,hK⟩ := unique_tail un
  exact no_regime (a:=a) (v:=v) (r:=r) (N:=K+r+L)
    ⟨ha,g,hv,fun i hi => hK i (by omega),by omega,fun i hi => lead i (by omega)⟩

end Sum301.ZeroOrder
