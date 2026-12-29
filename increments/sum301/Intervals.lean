import Branches
import PrefixGrowth

/-!
# From power-scale growth to complete decimal intervals

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/

namespace Sum301

theorem pref_strip {a : ℕ → ℕ} {r : ℕ} :
    ∀ x, Prefixes a r x → Prefixes a r (x/10) := by
  rintro x ⟨i,hi,h⟩
  obtain ⟨j,hj,_,e⟩ := sample_closed a r (i+1) x ⟨i,hi,by omega,h⟩
  exact ⟨j,hj,e⟩

/-- A positive root p and all its decimal extensions through depth k are
actual attained values. Internal and terminal zeros are allowed. -/
def Complete (a : ℕ → ℕ) (k p : ℕ) : Prop :=
  0 < p ∧ ∀ t ≤ k, ∀ d < 10^t, 10^t*p+d ∈ Set.range a

theorem guarded_one {a : ℕ → ℕ} {r : ℕ} (cut : Guarded a r)
    {x : ℕ} (hp : 0 < x) (he : Prefixes a r (10*x+1)) : x ∈ Set.range a := by
  obtain ⟨i,hi,v,h⟩ := he
  rw [Nat.add_comm (10*x),Nat.digits_add 10 (by decide) 1 x (by decide)
    (Or.inl (by decide)),List.reverse_cons,List.append_assoc] at h
  obtain ⟨j,_,hj⟩ := cut i hi x 1 v hp (by decide) h.symm
  exact ⟨j,hj⟩

theorem complete_of_level {a : ℕ → ℕ} {r : ℕ} (cut : Guarded a r) {k p : ℕ}
    (hp : 0 < p) (all : ∀ d < 10^(k+1), Prefixes a r (10^(k+1)*p+d)) :
    Complete a k p := by
  refine ⟨hp,?_⟩
  intro t ht d hd
  have fact : 10^(k+1) = 10^(k-t) * 10^(t+1) := by
    rw [← pow_add,show k-t+(t+1)=k+1 by omega]
  have hlt : 10^(k-t)*(10*d+1) < 10^(k+1) := by
    rw [fact,pow_succ' 10 t]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  have h := all _ hlt
  rw [fact, pow_succ' 10 t,
    show 10^(k-t)*(10*10^t)*p + 10^(k-t)*(10*d+1) =
      10^(k-t)*(10*(10^t*p+d)+1) by ring] at h
  have tr := strip _ (pref_strip (a:=a) (r:=r)) h (k-t)
  rw [Nat.mul_div_cancel_left _ (by positivity)] at tr
  exact guarded_one cut (by positivity) tr

/-- For each fixed width the family of complete roots has the same
full-growth criterion as the entire sequence. -/
theorem complete_iff {a : ℕ → ℕ} {r : ℕ} (cut : Guarded a r) (k : ℕ) :
    FullGrowth (Set.range a) ↔ FullGrowth (Complete a k) := by
  constructor
  · intro h
    apply full_nodes (Prefixes a r) (Complete a k) pref_strip (k+1)
    · exact fun _ hp he => complete_of_level cut hp he
    · exact (prefix_growth_iff cut).mpr h
  · intro h b hb
    obtain ⟨j,hj⟩ := h b hb
    refine ⟨j,fun S hs => hj S ?_⟩
    intro p hp ht
    apply hs _ hp
    change p ∈ Set.range a
    simpa only [pow_zero,one_mul,Nat.add_zero] using ht.2 0 (by omega) 0 (by simp)

theorem arbitrarily_far {G : ℕ → Prop} (hg : FullGrowth G) (N : ℕ) :
    ∃ p ≥ N, G p := by
  by_contra! h
  have bad : ¬ FullGrowth G := by
    intro hg'
    obtain ⟨j,hj⟩ := hg' (N+2) (by omega)
    cases j with
    | zero =>
      have hh := hj {0} (by intro x hx _;simp at hx; simp [show x=0 by omega])
      simp at hh
    | succ j =>
      have hh := hj (Finset.range N) (by
        intro x _ hx
        exact Finset.mem_range.mpr (lt_of_not_ge (fun he => h _ he hx)))
      rw [Finset.card_range] at hh
      have hn : N+2-1 ≤ (N+2-1)^(j+1) := Nat.le_self_pow (by omega) _
      omega
  exact bad hg

end Sum301
