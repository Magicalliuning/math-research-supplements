import HeadDelay
import Stable
/-!
# Fixed parity and periodic right continuations of actual projected heads

Liuning Peng (@Magicalliuning), with OpenAI Codex.
The marker of Marker.lean comes from the doubling congruence.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303.Heads
noncomputable section

def PeriodicSweep (p r P : ℕ) : Prop :=
  ∀ f : ℕ → ℕ, (∀ j, f j < 10) →
    ∃ s ≤ radius r, ∃ w : ℕ → ℕ, Function.Periodic w P ∧
      (∀ j < r, w (s+j) = f j) ∧ ∀ n, Late p n 0 w

/-- One period for every target and one phase for all shifts found.
Only the phase and period are required to be common across targets. -/
theorem periodic_sweep {r : ℕ} (hr : 0 < r) :
    ∃ P : ℕ, 0 < P ∧ P ≤ 32*r^2 ∧ (PeriodicSweep 0 r P ∨ PeriodicSweep 1 r P) := by
  let b := Nat.log 2 (r+r) + 1
  have hb : 0 < b := by unfold b;omega
  have hA : r+r ≤ 2^b := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (r+r)).le
  have ha : 2^b ≤ 2*(r+r) := by
    unfold b
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  let P := period b
  have pe : P+1 = 2^b*2^b*2 := per_val b
  have pos : 0 < P := by nlinarith
  have bd : P+2^b+r ≤ radius r := by
    unfold radius
    nlinarith [Nat.mul_le_mul ha ha]
  refine ⟨P,pos,by nlinarith [Nat.mul_le_mul ha ha],?_⟩
  by_contra bad
  unfold PeriodicSweep at bad
  have no₀ : ¬ PeriodicSweep 0 r P := fun h => bad (Or.inl h)
  have no₁ : ¬ PeriodicSweep 1 r P := fun h => bad (Or.inr h)
  unfold PeriodicSweep at no₀ no₁
  rw [not_forall] at no₀ no₁
  obtain ⟨u,hu⟩ := no₀
  obtain ⟨v,hv⟩ := no₁
  obtain ⟨du,nu⟩ := Classical.not_imp.mp hu
  obtain ⟨dv,nv⟩ := Classical.not_imp.mp hv
  let f := fun j => if j < r then u j else v (j-r)
  have df : ∀ j, f j < 10 := by
    intro j
    unfold f
    split
    · exact du _
    · exact dv _
  obtain ⟨w,dw,db,per,copy⟩ := marker hb hA f df
  -- Use a separate length parameter: the matched window need not have length k.
  let U := fun (i : Fin 2 × Fin P) (l : ℕ) =>
    ∃ k ≥ l, cut k % 2 = i.1.val ∧ ∀ j < l, D (headAt k+j) = w (i.2.val+j)
  have colors (B : ℕ) : ∃ i, ∃ l ≥ B, U i l := by
    obtain ⟨k,hk,_,⟨a,rfl⟩,e⟩ := projected (shifts pos dw db per) B B
    refine ⟨(⟨cut k%2,Nat.mod_lt _ (by decide)⟩,⟨a%P,Nat.mod_lt a pos⟩),B,le_rfl,k,hk,rfl,?_⟩
    intro j hj
    exact (e j hj).trans (per _ _ ((show a ≡ a%P [MOD P] from
      (Nat.mod_mod _ _).symm).add (Nat.ModEq.refl j)))
  obtain ⟨⟨p,a⟩,often⟩ := fixed_color U colors
  let W := fun j => w (a.val+j)
  have pw : Function.Periodic W P := by
    intro j
    unfold W
    rw [←Nat.add_assoc]
    exact per _ _ (Nat.add_mod_right _ _)
  have recurring (n : ℕ) : Late p.val n 0 W := by
    intro B
    obtain ⟨l,hl,k,hk,e,rep⟩ := often (B+n)
    exact ⟨k,by omega,e,fun j hj => rep j (by omega)⟩
  let s := P+2^b-a.val
  have hs : a.val+s=P+2^b := by unfold s;omega
  have payload (j : ℕ) (hj : j < r+r) : W (s+j) = f j := by
    unfold W
    rw [←Nat.add_assoc,hs]
    refine (per _ _ ?_).trans (copy _ hj)
    rw [Nat.add_assoc, Nat.add_comm P]
    exact Nat.add_mod_right _ _
  by_cases e : p.val = 0
  · apply nu
    refine ⟨s,by omega,W,pw,fun j hj => (payload j (by omega)).trans (if_pos hj),?_⟩
    rwa [e] at recurring
  · have e' : p.val = 1 := by omega
    apply nv
    refine ⟨s+r,by omega,W,pw,?_,?_⟩
    · intro j hj
      rw [Nat.add_assoc]
      simpa [f] using payload (r+j) (by omega)
    · rwa [e'] at recurring

/-- The period is common even though the progression offset need not be. -/
theorem repeat_at {p r P : ℕ} (sw : PeriodicSweep p r P)
    (f : ℕ → ℕ) (hf : ∀ j, f j < 10) :
    ∃ s ≤ radius r, ∀ n, Late p r (s+P*n) f := by
  obtain ⟨s,le,w,per,copy,late⟩ := sw f hf
  have eq (j n : ℕ) : w (s+P*n+j) = w (s+j) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,show s+(P*n+P)+j=s+P*n+j+P by omega,per _,ih]
  refine ⟨s,le,?_⟩
  intro n B
  obtain ⟨k,hk,phase,win⟩ := late (s+P*n+r) B
  refine ⟨k,hk,phase,?_⟩
  intro j hj
  rw [Nat.add_assoc,show headAt k= headAt k+0 by omega,win _ (by omega),eq,copy _ hj]
end
end Suffix303.Heads
#print axioms Suffix303.Heads.periodic_sweep
#print axioms Suffix303.Heads.repeat_at
