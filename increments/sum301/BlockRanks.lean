import TerminalRanks

/-!
# Carry ranks at arbitrary block width
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
namespace Sum301.Transport
open OMA.S_oeis_a301743 Crossings

def tile (w x k : ℕ) := (x/10^k)%10^w

theorem split_places (x w : ℕ) :
    x%10^(w+1) = x%10 + 10*(x/10%10^w) := by
  have h := Nat.mod_add_div (x%10^(w+1)) 10
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 10 (by omega : 1 ≤ w+1))] at h
  rw [pow_one,pow_succ 10 w,Nat.mod_mul_left_div_self] at h
  rw [pow_succ]
  exact h.symm

theorem tile_eq {x y h l : ℕ} (w : ℕ)
    (match_at : ∀ d < w, digit x (h+d) = digit y (l+d)) :
    tile w x h = tile w y l := by
  induction w generalizing h l with
  | zero => simp [tile,Nat.mod_one]
  | succ w ih =>
    have lo := match_at 0 (by omega)
    have hi := ih (h:=h+1) (l:=l+1) (by
      intro d hd
      rw [show h+1+d=h+(d+1) by omega,show l+1+d=l+(d+1) by omega]
      exact match_at (d+1) (by omega))
    simp only [Nat.add_zero,digit] at lo
    simp only [tile, pow_succ,←Nat.div_div_eq_div_mul] at hi
    unfold tile
    rw [split_places,split_places (y/10^l),lo,hi]

theorem tile_add (w x y k : ℕ) :
    ∃ c ≤ 1, tile w (x+y) k = (tile w x k + tile w y k + c)%10^w := by
  let b := 10^k
  have hb : 0 < b := by unfold b; positivity
  let c := (x%b + y%b)/b
  have hc : c < 2 := (Nat.div_lt_iff_lt_mul hb).mpr
    (by have := Nat.mod_lt x hb;have := Nat.mod_lt y hb;omega)
  have e : (x+y)/b = c+(x/b+y/b) := by
    have g : x+y = x%b+y%b+b*(x/b+y/b) := by
      rw [Nat.mul_add];have := Nat.mod_add_div x b;have := Nat.mod_add_div y b;omega
    rw [g,Nat.add_mul_div_left _ _ hb]
  refine ⟨c,by omega,?_⟩
  change ((x+y)/b)%10^w = (x/b%10^w+y/b%10^w+c)%10^w
  rw [e,Nat.add_comm c,Nat.add_mod (x/b+y/b),Nat.add_mod (x/b) (y/b),←Nat.add_mod]

/-- Every fixed-length stretch of low blocks eventually lies in S. -/
def LowBlocks (a : ℕ → ℕ) (w : ℕ) (S : ℕ → Prop) : Prop :=
  ∀ L, ∃ N, ∀ i ≥ N, ∀ j ≤ L, S (tile w (a i) j)

/-- A single incoming carry for a block must be consistent across all
digits of the block. Ranks can thereby exclude more than separate
single-digit tests. -/
theorem no_low_blocks {a : ℕ → ℕ} {s : ℕ} (cut : Guarded a s) (ha : Valid a)
    (w : ℕ) (S : ℕ → Prop) (rank : ℕ → ℕ)
    (inc : ∀ x y c, S x → S y → c ≤ 1 → S ((x+y+c)%10^w) →
      rank x < rank ((x+y+c)%10^w)) : ¬ LowBlocks a w S := by
  intro all
  have high (b K N : ℕ) : ∃ i ≥ N, ∀ k ≤ K, S (tile w (a i) k) ∧ b ≤ rank (tile w (a i) k) := by
    induction b generalizing K N with
    | zero =>
      obtain ⟨M,hM⟩ := all K
      exact ⟨N+M,by omega,fun k hk => ⟨hM _ (by omega) _ hk,Nat.zero_le _⟩⟩
    | succ b ih =>
      obtain ⟨M,hM⟩ := all K
      obtain ⟨H,I,hI⟩ := bounded_shift cut ha (K+w) (N+M)
      obtain ⟨B,hB⟩ := all (H+K)
      obtain ⟨i,hi,hp⟩ := ih (H+K) (I+B)
      obtain ⟨j,hj,h,hh,eq⟩ := hI i (by omega)
      refine ⟨j,by omega,?_⟩
      intro k hk
      have block : tile w (sums a i) (h+k) = tile w (a j) k := by
        apply tile_eq
        intro d hd
        rw [Nat.add_assoc]
        exact eq _ (by omega)
      obtain ⟨c,hc,he⟩ := tile_add w (a i) (a (i+1)) (h+k)
      have cg : (tile w (a i) (h+k) + tile w (a (i+1)) (h+k) + c)%10^w = tile w (a j) k :=
        he.symm.trans block
      have hs := hM j (by omega) k hk
      refine ⟨hs,?_⟩
      obtain ⟨hx,hr⟩ := hp (h+k) (by omega)
      have hy := hB (i+1) (by omega) (h+k) (by omega)
      rw [←cg] at hs ⊢
      exact hr.trans_lt (inc _ _ _ hx hy hc hs)
  obtain ⟨i,_,he⟩ := high ((Finset.range (10^w)).sup rank+1) 0 0
  have lo : rank (tile w (a i) 0) ≤ (Finset.range (10^w)).sup rank :=
    Finset.le_sup (Finset.mem_range.mpr (Nat.mod_lt _ (by positivity : 0 < 10^w)))
  exact (he 0 le_rfl).2.not_gt (Nat.lt_succ_of_le lo)

theorem pair_eq (x k : ℕ) :
    tile 2 x k = digit x k + 10*digit x (k+1) := by
  unfold tile digit
  rw [split_places (x/10^k) 1,pow_one,pow_succ,←Nat.div_div_eq_div_mul]

theorem pair_escape {a : ℕ → ℕ} (he : IsLexEarliest a)
    (R S : ℕ → Prop) (nz : ∀ x, R x → x ≠ 0)
    (pair : ∀ x y, R x → R y → S (x+10*y)) (rank : ℕ → ℕ)
    (inc : ∀ x y c, S x → S y → c ≤ 1 → S ((x+y+c)%100) → rank x < rank ((x+y+c)%100))
    (N : ℕ) : ∃ i ≥ N, ¬ R (a i%10) := by
  by_contra! h
  have ha := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex he).1
  have cut : Guarded a 12 := fun _ hi _ _ _ hm hd e =>
    OMA.R_oeis_a301743_R1_H2_R1_H2_R1.guarded_cut he ha hi hm hd e
  apply no_low_blocks cut ha 2 S rank inc
  intro L
  obtain ⟨J,hJ⟩ := stack cut ha R nz ⟨N,h⟩ (L+1)
  refine ⟨J,?_⟩
  intro i hi j hj
  rw [pair_eq]
  exact pair _ _ (hJ _ hi _ (by omega)) (hJ _ hi _ (by omega))

end Sum301.Transport
