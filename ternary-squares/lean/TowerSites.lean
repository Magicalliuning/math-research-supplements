import Repunit105

namespace HalfRuns
namespace Grow

/-- k distinct occurrences of the trit 2 in [a,b), by a strictly increasing list. -/
def Sites (X a b k : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i < k, a ≤ f i ∧ f i < b ∧ X/3^(f i)%3=2) ∧
    ∀ i j, i<j → j<k → f i<f j

theorem Sites.one {X a b i : ℕ} (hi : a≤i) (hj : i<b) (he : X/3^i%3=2) :
    Sites X a b 1 :=
  ⟨fun _ => i,fun _ _ => ⟨hi,hj,he⟩,by intro u v h t; omega⟩

theorem Sites.append {X a b c k m : ℕ} (h1 : Sites X a b k) (h2 : Sites X b c m)
    (hab : a≤b) (hbc : b≤c) : Sites X a c (k+m) := by
  obtain ⟨f,hf,hf'⟩ := h1
  obtain ⟨g,hg,hg'⟩ := h2
  refine ⟨fun i => if i<k then f i else g (i-k),?_,?_⟩
  · intro i hi
    dsimp only
    by_cases h : i<k
    · rw [if_pos h]
      obtain ⟨hh,hh',he⟩ := hf i h
      exact ⟨hh,by omega,he⟩
    · rw [if_neg h]
      obtain ⟨hh,hh',he⟩ := hg (i-k) (by omega)
      exact ⟨by omega,hh',he⟩
  · intro i j hij hj
    dsimp only
    by_cases h : j<k
    · rw [if_pos (by omega : i<k),if_pos h]
      exact hf' i j hij h
    · rw [if_neg h]
      by_cases h' : i<k
      · rw [if_pos h']
        exact lt_of_lt_of_le (hf i h').2.1 (hg (j-k) (by omega)).1
      · rw [if_neg h']
        exact hg' (i-k) (j-k) (by omega) (by omega)

theorem Sites.copy {X Y a b k : ℕ} (h : Sites X a b k) (s : ℕ)
    (he : ∀ i, a≤i → i<b → Y/3^(s+i)%3=X/3^i%3) :
    Sites Y (s+a) (s+b) k := by
  obtain ⟨f,hf,hf'⟩ := h
  refine ⟨fun i => s+f i,?_,?_⟩
  · intro i hi
    dsimp only
    obtain ⟨h1,h2,h3⟩ := hf i hi
    exact ⟨by omega,by omega,(he (f i) h1 h2).trans h3⟩
  · intro i j h1 h2
    dsimp only
    have := hf' i j h1 h2
    omega

theorem short_tail_square {x : ℕ} (h3 : 3 ∣ x) (h9 : ¬9 ∣ x) :
    x^2%27=9 := by
  obtain ⟨t,rfl⟩ := h3
  have h : t%3=1 ∨ t%3=2 := by omega
  have h1 : t^2%3=1 := by
    rw [Nat.pow_mod]
    rcases h with h|h <;> rw [h]
  rw [mul_pow,show 3^2=9 by decide]
  omega

theorem same_trit {X Y i n : ℕ} (he : Y%3^n = X%3^n) (hi : i<n) :
    Y/3^i%3=X/3^i%3 := by
  have h := congrArg (fun z => z%3^(i+1)) he
  rw [Nat.mod_mod_of_dvd Y (pow_dvd_pow 3 hi),
    Nat.mod_mod_of_dvd X (pow_dvd_pow 3 hi),pow_succ] at h
  have ht := congrArg (fun z => z/3^i) h
  rwa [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self] at ht

theorem top_copy {X Y i s : ℕ} (ht : Y/3^s=X-2) (ha : X%27=9) (hi : 3≤i) :
    Y/3^(s+i)%3=X/3^i%3 := by
  have h0 : (X-2)/3^3 = X/3^3 := by norm_num; omega
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [pow_add,← Nat.div_div_eq_div_mul,ht,pow_add,← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul X,h0]

theorem sites_grow {X Y n k : ℕ} (hn : 5≤n) (h : Sites X 3 n k)
    (ha : X%27=9) (hl : Y%3^n=X%3^n) (ht : Y/3^(104*n)=X-2)
    (hj : Y/3^(3*n-2)%3=2 ∨ Y/3^(3*n-1)%3=2) :
    Sites Y 3 (105*n) (2*k+2) := by
  have h1 : Sites Y 3 n k := by
    simpa using h.copy (Y:=Y) 0 (fun i _ hi => by simpa using same_trit hl hi)
  have h2 : Sites Y n (104*n) 1 := by
    rcases hj with hj|hj
    · exact Sites.one (by omega) (by omega) hj
    · exact Sites.one (by omega) (by omega) hj
  have h3 : Sites Y (104*n) (104*n+3) 1 := by
    refine Sites.one (i:=104*n+1) (by omega) (by omega) ?_
    rw [pow_succ,← Nat.div_div_eq_div_mul,ht]
    omega
  have h4 := h.copy (Y:=Y) (104*n) (fun _ hi _ => top_copy ht ha hi)
  have h5 := h1.append h2 (by omega) (by omega)
  have h6 := h3.append h4 (by omega) (by omega)
  have h7 := h5.append h6 (by omega) (by omega)
  rwa [show 104*n+n=105*n by omega,show k+1+(1+k)=2*k+2 by omega] at h7

end Grow
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Grow.Sites.one
#print axioms HalfRuns.Grow.Sites.append
#print axioms HalfRuns.Grow.Sites.copy
#print axioms HalfRuns.Grow.short_tail_square
#print axioms HalfRuns.Grow.same_trit
#print axioms HalfRuns.Grow.top_copy
#print axioms HalfRuns.Grow.sites_grow
