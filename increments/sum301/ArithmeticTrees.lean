import RichFailure

/-!
# Complete obstructions in every arithmetic progression
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
namespace Sum301
open OMA.S_oeis_a301743
open scoped Classical

/-- A bounded number of appended digits does not lower full growth,
even when the choice of the appended string depends on the root. -/
theorem extend_growth {F G : ℕ → Prop} (g : FullGrowth F) (k : ℕ)
    (rule : ∀ p, F p → ∃ z < 10^k, G (10^k*p+z)) : FullGrowth G := by
  by_contra bad
  obtain ⟨K,hK⟩ := dilute bad 1 (by decide)
  let b := K+10^k+2
  have wk : 0 < (10:ℕ)^k := by positivity
  have hb : 1<b := by unfold b;omega
  obtain ⟨j,hj,large⟩ := beats_linear g b b hb
  let S := below G (b^(j+1))
  have cap : S.card ≤ (b-1)^(j+1) := by
    simpa only [one_mul] using hK b (by unfold b;omega) (j+1) (by omega)
  have sub : below F (b^j) ⊆ S.image (fun y => y/10^k) := by
    intro p hp
    obtain ⟨hh,hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨z,hz,hg⟩ := rule p hp
    have lt : 10^k*p+z < b^(j+1) := by
      have h1 := Nat.mul_le_mul (show 10^k ≤ b by unfold b;omega)
        (show p+1 ≤ b^j from Finset.mem_range.mp hh)
      rw [Nat.mul_succ] at h1
      rw [pow_succ'];omega
    refine Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,hg⟩,?_⟩
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hz,Nat.zero_add]
  have le := (Finset.card_le_card sub).trans (Finset.card_image_le.trans cap)
  rw [pow_succ'] at le
  have h : b-1 ≤ 1+b*j := by have := Nat.le_mul_of_pos_right b hj;omega
  exact large.not_ge (le.trans (Nat.mul_le_mul_right _ h))

theorem restrict_tree {a : ℕ → ℕ} {h k p z : ℕ}
    (hp : ObstructionTree a (h+k) p) (hz : z < 10^h) :
    ObstructionTree a k (10^h*p+z) := by
  have transform (t : ℕ) (ht : t ≤ k) (d : ℕ) (hd : d < 10^t) :
      h+t ≤ h+k ∧ 10^t*z+d < 10^(h+t) ∧
        10^t*(10^h*p+z)+d=10^(h+t)*p+(10^t*z+d) := by
    rw [Nat.add_comm h t,pow_add]
    refine ⟨by omega,?_,by ring⟩
    have h := Nat.mul_le_mul_left (10^t) (show z+1 ≤ 10^h from hz)
    rw [Nat.mul_succ] at h;omega
  have pos := hp.1.1
  refine ⟨⟨by positivity,?_⟩,?_⟩
  · intro t ht d hd
    obtain ⟨e,f,g⟩ := transform _ ht _ hd
    rw [g]
    exact hp.1.2 _ e _ f
  · intro Q hQ t ht d hd
    obtain ⟨e,f,g⟩ := transform _ ht _ hd
    rw [g]
    exact hp.2 Q hQ _ e _ f

theorem reach_mod (x q r : ℕ) (hr : r < q) : ∃ z < q, (x+z)%q = r := by
  have h := Nat.mod_lt x (by omega : 0 < q)
  rcases le_or_gt (x%q) r with hle|hgt
  · refine ⟨r-x%q,by omega,?_⟩
    rw [Nat.add_mod,Nat.mod_eq_of_lt (by omega : r-x%q < q),
      Nat.add_sub_of_le hle,Nat.mod_eq_of_lt hr]
  · refine ⟨q+r-x%q,by omega,?_⟩
    rw [Nat.add_mod,Nat.mod_eq_of_lt (by omega : q+r-x%q < q),
      Nat.add_sub_of_le (by omega : x%q ≤ q+r),Nat.add_mod_left,Nat.mod_eq_of_lt hr]

theorem progression_trees {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (growth : FullGrowth (Set.range a)) {m : ℕ} (hm : 0 < m) (miss : ¬ ∃ i, a i = m)
    (k q r : ℕ) (hr : r < q) :
    FullGrowth (fun p => p%q=r ∧ ObstructionTree a k p) := by
  apply extend_growth (failure_trees ha growth hm miss (q+k)) q
  intro p hp
  obtain ⟨z,hz,e⟩ := reach_mod (10^q*p) q r hr
  have lt := hz.trans (Nat.lt_pow_self (by decide : 1<10))
  exact ⟨z,lt,e,restrict_tree hp lt⟩

theorem ordinary_progression_test {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (growth : FullGrowth (Set.range a)) {P : ℕ → Prop} (between : Between a P) :
    (∀ m, 0 < m → ∃ i, a i=m) ↔
    ∃ q r : ℕ, r < q ∧ ¬ FullGrowth (fun x => x%q=r ∧ Stuck P x) := by
  constructor
  · intro h
    have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
    have no := ((stuck_growth_test ha between).mp ⟨hv.2.1,hv.1,h⟩).2
    refine ⟨1,0,by decide,?_⟩
    intro g
    apply no
    intro b hb
    obtain ⟨j,hj⟩ := g b hb
    exact ⟨j,fun S hs => hj S (fun x hx e => hs x hx e.2)⟩
  · rintro ⟨q,r,hr,hg⟩ m hm
    by_contra miss
    apply hg
    intro b hb
    obtain ⟨j,hj⟩ := progression_trees ha growth hm miss 0 q r hr b hb
    refine ⟨j,fun S hs => hj S ?_⟩
    rintro x hx ⟨e,tree⟩
    have h := tree.2 P between 0 le_rfl 0 (by decide)
    simp only [pow_zero,one_mul,Nat.add_zero] at h
    exact hs x hx ⟨e,h⟩

end Sum301
