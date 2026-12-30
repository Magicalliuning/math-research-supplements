import CyclicHeads
/-!
# Logarithmically many exceptional projected offsets

Liuning Peng (@Magicalliuning), with OpenAI Codex.
The two elementary Bernoulli lemmas are adapted from the author's
ResidueDense.lean with Gemini 4 Neon.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303.Heads
noncomputable section
open scoped Classical

private theorem succ_pow_ge_mul (a k : ℕ) : a ^ k + k * a ^ (k - 1) ≤ (a + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [pow_succ (a + 1), pow_succ a]
      have h1 : (a ^ (k + 1) + (k + 1) * a ^ k) * (a + 1) ≤ (a + 1) ^ (k + 1) * (a + 1) :=
        Nat.mul_le_mul_right (a + 1) ih
      have h2 : a ^ (k + 1) * a + (k + 2) * a ^ (k + 1) ≤
          (a ^ (k + 1) + (k + 1) * a ^ k) * (a + 1) := by
        rw [pow_succ a k]
        nlinarith [Nat.zero_le (a ^ k)]
      exact h2.trans h1

/-- Pure `ℕ` Bernoulli bound: `2 * (M - 1) ^ M ≤ M ^ M` for every `M ≥ 2`. -/
private theorem bernoulli_pow_two {M : ℕ} (hM : 2 ≤ M) : 2 * (M - 1) ^ M ≤ M ^ M := by
  have h1 := succ_pow_ge_mul (M - 1) M
  rw [Nat.sub_add_cancel (by omega : 1 ≤ M)] at h1
  have h2 : (M - 1) ^ M ≤ M * (M - 1) ^ (M - 1) := by
    calc (M - 1) ^ M = (M - 1) ^ ((M - 1) + 1) := by congr 1; omega
      _ = (M - 1) * (M - 1) ^ (M - 1) := pow_succ' _ _
      _ ≤ M * (M - 1) ^ (M - 1) := Nat.mul_le_mul_right _ (by omega)
  omega


theorem defect_count {a M q R n : ℕ} (hm : 2 ≤ M) (ha : 0 < a)
    (ab : a ≤ q*R) (loss : R*M^n ≤ a*(M-1)^n) :
    n < M*(Nat.log 2 q+1) := by
  let l := Nat.log 2 q+1
  have qlt : q < 2^l := Nat.lt_pow_succ_log_self (by decide) q
  by_contra! bad
  have d : 2^l*(M-1)^n ≤ M^n := by
    obtain ⟨k,he⟩ := Nat.exists_eq_add_of_le bad
    rw [he,pow_add (M-1) (M*l),pow_add M (M*l),←mul_assoc]
    apply Nat.mul_le_mul _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
    rw [pow_mul,pow_mul,←mul_pow]
    exact Nat.pow_le_pow_left (bernoulli_pow_two hm) _
  have pos : 0 < a*(M-1)^n := Nat.mul_pos ha (Nat.pow_pos (by omega))
  have e := Nat.mul_lt_mul_of_pos_right qlt pos
  exact e.not_ge (calc
    _ = a*(2^l*(M-1)^n) := by ring
    _ ≤ a*M^n := Nat.mul_le_mul_left _ d
    _ ≤ (q*R)*M^n := Nat.mul_le_mul_right _ ab
    _ = q*(R*M^n) := by ring
    _ ≤ q*(a*(M-1)^n) := Nat.mul_le_mul_left _ loss)

def FailsAt (p r s : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ j, f j < 10) ∧ ¬ Late p r s f

/-- A single phase works for all patch sizes and all disjoint selections of
exceptional offsets on the same cycle. The excluded word can change at each offset. -/
theorem cycle_bound {q : ℕ} (odd : Odd q) :
    ∃ p < 2, ∀ (r : ℕ) (T : Finset ℕ), 0 < r →
      Function.Injective (fun x : ↥T × Fin r => ((x.1.val+x.2.val : ℕ) : ZMod q)) →
      (∀ s ∈ T, FailsAt p r s) →
      T.card < 10^r*(Nat.log 2 (2*q^2)+1) := by
  let _ : NeZero q := ⟨by obtain ⟨b,h⟩ := odd;omega⟩
  obtain ⟨p,hp,many⟩ := many_rays odd
  refine ⟨p,hp,?_⟩
  intro r T hr inj bad
  have ex (s : ↥T) := bad s.val s.property
  unfold FailsAt at ex
  choose f dec no using ex
  let exclude := fun (s : ↥T) (j : Fin r) => (⟨f s j.val,dec s _⟩ : Fin 10)
  have cost := exclusion_cost (pool q p) _ inj exclude (by
    intro w hw i eq
    have h : Ray p w := (Finset.mem_filter.mp hw).2
    apply no i
    intro B
    obtain ⟨k,hk,phase,win⟩ := h (i.val+r) B
    refine ⟨k,hk,phase,?_⟩
    intro j hj
    have e := win (i.val+j) (by omega)
    rw [Nat.add_zero,←Nat.add_assoc] at e
    exact e.trans (congrArg Fin.val (congrFun eq ⟨j,hj⟩)))
  rw [Fintype.card_coe] at cost
  have hm : 2 ≤ 10^r :=
    le_trans (by decide : 2 ≤ 10^1) (Nat.pow_le_pow_right (by decide) hr)
  exact defect_count hm (by positivity) many cost

/-- All delays on a grid of mesh r, starting at arbitrary a. This is
uniform in the location of the grid, even far past the period q. -/
def gaps (p r a n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun i => FailsAt p r (a+r*i))

theorem grid_bound {q : ℕ} (odd : Odd q) :
    ∃ p < 2, ∀ r a n : ℕ, 0 < r → r*n ≤ q →
      (gaps p r a n).card < 10^r*(Nat.log 2 (2*q^2)+1) := by
  obtain ⟨p,hp,cap⟩ := cycle_bound odd
  refine ⟨p,hp,?_⟩
  intro r a n hr fits
  let T := gaps p r a n
  let S := T.image (fun i => a+r*i)
  have card : S.card = T.card := by
    apply Finset.card_image_of_injective
    intro i j h
    exact Nat.eq_of_mul_eq_mul_left hr (Nat.add_left_cancel h)
  have bad (s) (hs : s ∈ S) : FailsAt p r s := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
    exact (Finset.mem_filter.mp hi).2
  change T.card < _
  rw [←card]
  apply cap r S hr _ bad
  rintro ⟨⟨x,hx⟩,⟨i,hi⟩⟩ ⟨⟨y,hy⟩,⟨j,hj⟩⟩ eq
  change ((x+i:ℕ):ZMod q) = ((y+j:ℕ):ZMod q) at eq
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  have bound {u i : ℕ} (hu : u ∈ T) (hi : i < r) : r*u+i < q := by
    have t := Nat.mul_le_mul_left r (show u+1 ≤ n from Finset.mem_range.mp (Finset.mem_filter.mp hu).1)
    rw [Nat.mul_succ] at t
    omega
  rw [Nat.add_assoc,Nat.add_assoc a,Nat.cast_add a,Nat.cast_add a] at eq
  have mod : r*u+i ≡ r*v+j [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (add_left_cancel eq)
  have same := mod.eq_of_lt_of_lt (bound hu hi) (bound hv hj)
  have du := congrArg (fun x => x%r) same
  change (r*u+i)%r=(r*v+j)%r at du
  rw [add_comm (r*u),add_comm (r*v),Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at du
  subst j
  have uv : u=v := Nat.eq_of_mul_eq_mul_left hr (Nat.add_right_cancel same)
  subst v
  rfl
end
end Suffix303.Heads
#print axioms Suffix303.Heads.cycle_bound
#print axioms Suffix303.Heads.grid_bound
