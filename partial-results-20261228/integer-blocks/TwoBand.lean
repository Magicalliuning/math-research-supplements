import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
A permutation construction for two intervals of integers.
The two columns are indexed by the original number of positions. No dilation is used.
Written with OpenAI Codex in work on the equal-size equal-sum block problem.
-/
namespace DenewadePair

structure Perm (N : ℕ) (f : ℕ → ℕ) : Prop where
  bound : ∀ i, i < N → f i < N
  one : ∀ i, i < N → ∀ j, j < N → f i = f j → i = j

def jump (N L b i : ℕ) : ℕ :=
  if N-b ≤ i then i+L else i

def TwoBand (N L b t : ℕ) : Prop :=
  ∃ p q : ℕ → ℕ, Perm N p ∧ Perm N q ∧
    ∀ i, i < N → p i + jump N L b (q i) = 2*i + t

private theorem revPerm {N : ℕ} {p : ℕ → ℕ} (h : Perm N p) :
    Perm N (fun i => N-1-p (N-1-i)) := by
  constructor
  · intro i hi
    omega
  · intro i hi j hj he
    have h1 := h.bound (N-1-i) (by omega)
    have h2 := h.bound (N-1-j) (by omega)
    have := h.one (N-1-i) (by omega) (N-1-j) (by omega) (by omega)
    omega

theorem mirror {N L b t : ℕ} (hb : b ≤ N) (ht : t ≤ L)
    (h : TwoBand N L (N-b) (L-t)) : TwoBand N L b t := by
  obtain ⟨p,q,hp,hq,hs⟩ := h
  refine ⟨_,_,revPerm hp,revPerm hq,?_⟩
  intro i hi
  have hi' : N-1-i < N := by omega
  have h1 := hp.bound _ hi'
  have h2 := hq.bound _ hi'
  have h3 := hs _ hi'
  unfold jump at *
  split_ifs at * <;> omega

theorem extend {N L b t : ℕ} (hb : b ≤ N) (ht : t ≤ L) (ha : L-t ≤ N-b)
    (h : TwoBand (N-b) b (L-t) t) : TwoBand N L b t := by
  obtain ⟨p,q,hp,hq,hs⟩ := h
  let u := fun i => if i < N-b then jump (N-b) b (L-t) (q i) else i-(L-t)
  let v := fun i => if i < N-b then p i else i
  have hu : Perm N u := by
    constructor
    · intro i hi
      dsimp only [u,jump]
      split_ifs with hlt
      · have := hq.bound i hlt; omega
      · have := hq.bound i hlt; omega
      · omega
    · intro i hi j hj he
      by_cases h₁ : i < N-b
      · have hq₁ := hq.bound i h₁
        by_cases h₂ : j < N-b
        · have hq₂ := hq.bound j h₂
          apply hq.one i h₁ j h₂
          simp only [u,if_pos h₁,if_pos h₂,jump] at he
          split_ifs at he <;> omega
        · simp only [u,if_pos h₁,if_neg h₂,jump] at he
          split_ifs at he <;> omega
      · by_cases h₂ : j < N-b
        · have hq₂ := hq.bound j h₂
          simp only [u,if_neg h₁,if_pos h₂,jump] at he
          split_ifs at he <;> omega
        · simp only [u,if_neg h₁,if_neg h₂] at he
          omega
  have hv : Perm N v := by
    constructor
    · intro i hi
      dsimp only [v]
      split_ifs with hlt
      · have := hp.bound i hlt; omega
      · omega
    · intro i hi j hj he
      dsimp only [v] at he
      split_ifs at he with h₁ h₂ h₂
      · exact hp.one _ h₁ _ h₂ he
      · have := hp.bound _ h₁; omega
      · have := hp.bound _ h₂; omega
      · exact he
  refine ⟨u,v,hu,hv,?_⟩
  intro i hi
  by_cases hlt : i < N-b
  · have h₁ := hp.bound i hlt
    have h₂ := hs i hlt
    simp only [v,u,if_pos hlt]
    rw [show jump N L b (p i) = p i by simp [jump, Nat.not_le.mpr h₁]]
    omega
  · simp only [v,u,if_neg hlt,jump,if_pos (le_of_not_gt hlt)]
    omega

private theorem base {N L : ℕ} : TwoBand N L 0 0 := by
  have h : Perm N id := ⟨fun _ hi => hi,fun _ _ _ _ eq => eq⟩
  exact ⟨id,id,h,h,by
    intro i hi
    simp only [id,jump,Nat.sub_zero,if_neg (Nat.not_le.mpr hi)]
    omega⟩

theorem twoBand (N L b t : ℕ) (hN : 0 < N) (hL : L ≤ N) (hb : b ≤ N)
    (h : b*L = N*t) : TwoBand N L b t := by
  induction N using Nat.strong_induction_on generalizing L b t with
  | h N ih =>
    have half (B T : ℕ) (hB : B ≤ N) (hh : 2*B ≤ N) (he : B*L=N*T) :
        TwoBand N L B T := by
      by_cases h₀ : B=0
      · have hT : T = 0 := by
          subst B
          have hprod : N*T = 0 := by omega
          exact (Nat.mul_eq_zero.mp hprod).resolve_left (by omega)
        rw [h₀,hT]
        exact base
      have ht : T ≤ L := by
        apply Nat.le_of_mul_le_mul_left _ hN
        rw [← he]
        exact Nat.mul_le_mul_right _ hB
      have hu : L-T ≤ N-B := by
        apply Nat.le_of_mul_le_mul_left _ hN
        have h1 : (N-B)*L ≤ (N-B)*N := Nat.mul_le_mul_left _ hL
        rw [Nat.mul_sub_left_distrib,← he,← Nat.sub_mul,mul_comm N (N-B)]
        exact h1
      apply extend hB ht hu
      apply ih (N-B) (by omega) _ _ _ (by omega) (by omega) hu
      rw [Nat.sub_mul,Nat.sub_mul,mul_comm L B,he,mul_comm T B]
    by_cases hhalf : 2*b ≤ N
    · exact half b t hb hhalf h
    have ht : t ≤ L := by
      apply Nat.le_of_mul_le_mul_left _ hN
      rw [← h]
      exact Nat.mul_le_mul_right _ hb
    apply mirror hb ht
    apply half _ _ (by omega) (by omega)
    rw [Nat.sub_mul, Nat.mul_sub_left_distrib, h]

end DenewadePair
