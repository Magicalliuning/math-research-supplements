import BitSwap
import RowPrecision

/-! A single host giving both real precision near a prescribed value
and a transposition controlling the next binary digit. -/
namespace OMA.S_half_connected_spanning_subgraphs.Tune
open Matching SimpleGraph Colors FairStates Equiv Finset
open scoped Classical
variable {m k s u : ℕ}

lemma loss_down {k : ℕ} (hk : 4 ≤ k) :
    loss (k+1) + ((k+1:ℕ):ℝ) * step (k+1+1) ≤ loss k + k*step (k+1) := by
  have ht : (4:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hp : 0 ≤ (3/4:ℝ)^(k-2) := by positivity
  have hq := step_pos k
  unfold loss
  simp only [Nat.cast_add,Nat.cast_one]
  rw [show k+1+1-2=k-2+2 by omega, show k+1-2=k-2+1 by omega,pow_add (3/4:ℝ) (k-2) 2,
    pow_succ (3/4:ℝ) (k-2)]
  unfold step at *
  rw [pow_succ (1/2:ℝ) (k+1),pow_succ (1/2:ℝ) k]
  linarith only [hp,hq,mul_le_mul_of_nonneg_right ht hp,
    mul_le_mul_of_nonneg_right ht hq.le]

lemma loss_bound (hm : 16 ≤ m) (hk : 8*m ≤ k) :
    loss k + k*step (k+1) ≤ step m/64 := by
  induction k,hk using Nat.le_induction with
  | base => simpa only [Nat.cast_mul,Nat.cast_ofNat] using error_budget hm
  | succ k hk ih => exact (loss_down (by omega)).trans ih

theorem tune_host (hs : 2 ≤ s) (hb : 2^s ≤ m) (hm : 16 ≤ m)
    (hk : 8*m ≤ k) (y : ℝ) (hy : 1/3 < y) (hy' : y ≤ 1) :
    ∃ S : Columns k, regular S ∧
      ∀ π, s ≤ (wire S π).minDegree ∧
        y-step m/64 ≤ rel (wire S π) ∧ rel (wire S π) < y+step m/64 := by
  have hl : s ≤ m := by have := Nat.lt_two_pow_self (n:=s);omega
  obtain ⟨r,d,hr,hd,he,hf⟩ := tune hs (show s ≤ m+6 by omega) y hy hy'
  have ha : Admissible k r d := by
    refine ⟨by omega,?_⟩
    intro j hj
    have := hd j hj
    omega
  refine ⟨pattern ha,pattern_regular ha,?_⟩
  intro π
  have hp := wire_estimate (by omega : 0 < k) (pattern ha) π
  dsimp only at hp
  rw [exact_product ha] at hp
  have ht : step (m+6) = step m/64 := by unfold step;rw [pow_add];ring
  rw [ht] at hf
  obtain ⟨hlo,hhi⟩ := pad_bounds d r k
  refine ⟨wire_floor _ _ _ (by omega) ?_,?_,hp.2.trans_lt (hhi.trans_lt hf)⟩
  · intro j
    rw [pattern_size]
    split
    next h => exact (hd _ h).1
    next => omega
  linarith only [hlo,he,hp.1,loss_bound hm hk]

def Both (G : SimpleGraph (Fin (3*k+1))) (y : ℝ) (m s : ℕ) : Prop :=
  s ≤ G.minDegree ∧ y-step m/64 ≤ rel G ∧ rel G < y+step m/64

theorem two_metrics (hs : 2 ≤ s) (hb : 2^s ≤ m) (hm : 16 ≤ m)
    (hk : 8*m ≤ k) (hu : k+1 = 2^u) (y : ℝ) (hy : 1/3 < y) (hy' : y ≤ 1) :
    ∃ S : Columns k, regular S ∧ (∀ π, Both (wire S π) y m s) ∧
      (∀ π, 2^(k-u) ∣ connectingCount (wire S π)) ∧
      ∃ (π : Order k) (i j : Labels k), i ≠ j ∧
        2^(k-u+1) ∣ connectingCount (wire S π) ∧
        ¬ 2^(k-u+1) ∣ connectingCount (wire S (swap i j * π)) := by
  have hp : 0 < u := by
    by_contra! h;rw [show u=0 by omega,pow_zero] at hu;omega
  obtain ⟨S,hS,hb'⟩ := tune_host hs hb hm hk y hy hy'
  have he : k-u = cost k := by have := cost_peak hu; omega
  rw [he]
  exact ⟨S,hS,hb',(wire_bits (by omega) hp hu S hS)⟩

theorem powers (s : ℕ) (hs : 4 ≤ s) :
    ∃ (k : ℕ) (S : Columns k), k+1 = 2^(s+4) ∧ (∀ π, Both (wire S π) (1/2) (2^s) s) ∧
      ∃ (π : Order k) (i j : Labels k), i ≠ j ∧
        2^(k-(s+4)+1) ∣ connectingCount (wire S π) ∧
        ¬ 2^(k-(s+4)+1) ∣ connectingCount (wire S (swap i j * π)) := by
  let k := 16*2^s-1
  have hm : 16 ≤ 2^s := (show 16 = 2^4 by decide) ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hs
  have hu : k+1 = 2^(s+4) := by unfold k;rw [pow_add];omega
  obtain ⟨S,_,h,_,he⟩ := two_metrics (by omega : 2 ≤ s) (le_refl (2^s)) hm
    (show 8*2^s ≤ k by unfold k;omega) hu (1/2) (by norm_num) (by norm_num)
  exact ⟨k,S,hu,h,he⟩

#check two_metrics
#print axioms two_metrics
#print axioms powers
end OMA.S_half_connected_spanning_subgraphs.Tune
