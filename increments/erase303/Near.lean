import Marker
/-! Quadratic bounds for prescribed windows. Liuning Peng, with OpenAI Codex. -/
namespace Suffix303
noncomputable section

theorem shifts {w : ℕ → ℕ} {P : ℕ} (hp : 0 < P) (hw : ∀ j, w j < 10)
    (hd : ∀ j, w (2*j) = w j) (per : ∀ x y, x ≡ y [MOD P] → w x = w y) :
    Rays (fun f => ∃ s : ℕ, f = fun j => w (s+j)) := by
  constructor
  · exact ⟨_,0,rfl⟩
  · rintro _ ⟨s,rfl⟩ j
    exact hw _
  · rintro _ ⟨s,rfl⟩ t
    exact ⟨s+t,by funext j;rw [Nat.add_assoc]⟩
  · rintro _ ⟨s,rfl⟩
    refine ⟨_,⟨2*(s+P)-1,rfl⟩,?_⟩
    intro j
    change w (2*(s+P)-1+(2*j+1)) = w (s+j)
    rw [show 2*(s+P)-1+(2*j+1) = 2*(s+j+P) by omega,hd]
    exact per _ _ (Nat.add_mod_right _ _)

/-- For any t-digit target, a copy starts at most 10t² digits beyond
arbitrarily late projected cuts. Both the offset and orientation may vary. -/
theorem near (t : ℕ) (ht : 0 < t) (f : ℕ → ℕ) (hf : ∀ j, f j < 10) (B : ℕ) :
    ∃ k ≥ B, ∃ s, 2 ≤ s ∧ s ≤ 10*t^2 ∧
      ∀ j < t, D (headAt k+s+j) = f j := by
  let b := Nat.log 2 t + 1
  have hb : 0 < b := by unfold b;omega
  have hA : t ≤ 2^b := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t).le
  have ha : 2^b ≤ 2*t := by
    unfold b
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 ht.ne')
  have ha' : 2 ≤ 2^b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  have pe := per_val b
  have pos : 0 < period b := by nlinarith
  have bd : period b + 2^b ≤ 10*t^2 := by
    nlinarith [Nat.mul_le_mul ha ha]
  obtain ⟨w,hw,hd,hp,copy⟩ := marker hb hA f hf
  obtain ⟨k,hk,_,⟨u,rfl⟩,e⟩ := projected (shifts pos hw hd hp) B (period b + 2^b + t)
  let s := period b + 2^b - u % period b
  have hrem := Nat.mod_lt u pos
  have lo : 2 ≤ s := by unfold s;omega
  have hi : s ≤ period b + 2^b := by unfold s;omega
  have same : u+s ≡ 2^b [MOD period b] := by
    have h : u ≡ u % period b [MOD period b] := (Nat.mod_mod _ _).symm
    apply (h.add (Nat.ModEq.refl s)).trans
    rw [show u % period b + s = period b + 2^b by unfold s;omega, Nat.add_comm]
    exact Nat.add_mod_right _ _
  refine ⟨k,hk,s,lo,hi.trans bd,?_⟩
  intro j hj
  rw [Nat.add_assoc,e _ (by omega)]
  change w (u+(s+j)) = f j
  rw [←Nat.add_assoc,hp _ _ (same.add (Nat.ModEq.refl j)),copy _ hj]

/-- The bound also gives a bounded left context within *one* arbitrarily late
term. Its occurrence is forced by a longer competitor at the projected cut. -/
theorem near_term (t : ℕ) (ht : 0 < t) (f : ℕ → ℕ) (hf : ∀ j, f j < 10) (B : ℕ) :
    ∃ i ≥ B, ∃ o, o ≤ 20*t^2 ∧ o+t ≤ (W i).length ∧
      ∀ j < t, (W i).getD (o+j) 0 = f j := by
  let n := cut B + t
  obtain ⟨K,hK⟩ := wide (20*t^2+2*n+3)
  obtain ⟨k,hk,s,lo,hi,e⟩ := near t ht (fun j => f (2*j+1)) (fun _ => hf _) K
  have wide' := hK k hk
  have left : cut k+1 < 2*(headAt k+s) := by unfold headAt;omega
  have right : 2*(headAt k+s+n)+1 < cut (k+1) := by rw [add];unfold headAt;omega
  obtain ⟨i,_,o,hw,eo,ej⟩ := lift left right f hf
  have late : B ≤ i := by
    by_contra! h
    have c := mono.monotone (show i+1 ≤ B by omega)
    rw [add] at c
    unfold n at hw
    omega
  refine ⟨i,late,o,by unfold headAt at eo;omega,by unfold n at hw;omega,?_⟩
  intro j hj
  rw [ej _ (by unfold n;omega)]
  split
  · rfl
  · rw [e _ (by omega)]
    rw [show 2*(j/2)+1=j by omega]
end
end Suffix303
#print axioms Suffix303.near
#print axioms Suffix303.near_term

namespace Suffix303

/-- A witness with at most 20 ceil(t/2)^2 + 1 digits before the suffix.
This bounds the value's length, without bounding the time of its appearance. -/
theorem short_suffix (t : ℕ) (ht : 0 < t) (f : ℕ → ℕ) (hf : ∀ j, f j < 10) :
    ∃ i o, o ≤ 20*((t+1)/2)^2+1 ∧ o+t = (W i).length ∧
      ∀ j < t, (W i).getD (o+j) 0 = f j := by
  let v := (t+1)/2
  let n := v-1
  let pad := 2*v-t
  have h : 0 < v := by unfold v;omega
  have small : pad ≤ 1 := by unfold pad v;omega
  have width : pad+t = 2*n+2 := by unfold pad n v;omega
  let g (j : ℕ) := f (j-pad)
  obtain ⟨K,hK⟩ := wide (20*v^2+2*n+3)
  obtain ⟨k,hk,s,lo,hi,e⟩ := near v h (fun j => g (2*j+1)) (fun _ => hf _) K
  have wide' := hK k hk
  have left : cut k+1 < 2*(headAt k+s) := by unfold headAt;omega
  have right : 2*(headAt k+s+n)+1 < cut (k+1) := by rw [add];unfold headAt;omega
  obtain ⟨i,_,o,hw,eo,ej⟩ := lift left right g (fun _ => hf _)
  refine ⟨i,o+pad,?_,by omega,?_⟩
  · change o+pad ≤ 20*v^2+1
    unfold headAt at eo;omega
  intro j hj
  have lj : pad+j < 2*n+2 := by omega
  have hj' : (pad+j)/2 < v := by unfold n at lj;omega
  rw [Nat.add_assoc,ej _ lj]
  split
  · simp [g]
  · rw [e _ hj',show 2*((pad+j)/2)+1 = pad+j by omega]
    simp [g]
end Suffix303
#print axioms Suffix303.short_suffix
