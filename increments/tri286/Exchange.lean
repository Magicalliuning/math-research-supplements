import Transport
import Parity

/-! Opposite signed weights on the two orientations compare the input
and opposite counts for any parity, including the central column among
the nonnegative marks. All inequalities in this module are finite. -/
namespace Tri286.Transport
open Finset Tri286.Offset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open scoped Classical

def comp (f : ℕ → ℕ) (i : ℕ) := 1-f i

lemma full_cone (n : ℕ) : 2*cone (fun _ => 1) n=(n:ℤ)*n+n := by
  simp only [cone,Nat.cast_one,one_mul]
  exact_mod_cast weight_full_Y n

lemma comp_cone (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (n : ℕ) :
    2*cone (comp f) n=(n:ℤ)*n+n-2*cone f n := by
  have e : cone (comp f) n = cone (fun _ => 1) n - cone f n := by
    rw [cone,cone,cone,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [comp,Nat.cast_sub (hf i),sub_mul]
  rw [e,mul_sub,full_cone]

lemma comp_tally (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (w : ℕ → ℤ) (n : ℕ) :
    tally (comp f) (fun i => -w i) n=tally f w n-tally (fun _ => 1) w n := by
  rw [tally,tally,tally,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [comp,Nat.cast_sub (hf i)]
  ring

noncomputable def gap (r : ℕ → ℕ) (n : ℕ) : ℤ :=
  2*(cone (src r 0 0) n-cone (far r 0 0) n)

noncomputable def bias (r : ℕ → ℕ) (w : ℕ → ℤ) (n : ℕ) : ℤ :=
  tally (src r 0 0) w n + tally (far r 0 0) w n - tally (fun _ => 1) w n

variable {v : ℕ} {r : ℕ → ℕ}

theorem exchange (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (n c d h : ℕ) (e : n=c+2*d) (w : ℕ → ℤ)
    (bw : ∀ i, |w i| ≤ (h:ℤ)) (phase : ∀ i j : ℕ, i%2=j%2 → w i=w j) :
    (n:ℤ)*n+n-((c:ℤ)*c+c)+2*(bias r w n-bias r w c) ≤
      gap r n+gap r c+4*((d:ℤ)*d+d+(h:ℤ)*h+h) := by
  let y (i : ℕ) := 2*r i-i
  have rel (i : ℕ) : y i+i=2*r i := by have := (hr i).1;dsimp [y];omega
  have yi : Function.Injective y := by
    intro i j e
    have := rel i
    have := rel j
    exact projection_inj_Y r hr i j (Or.inr (by omega))
  have far_y (i : ℕ) : far r 0 0 (y i)=src r 0 0 i := by
    simp only [far,src,add_zero,mul_zero]
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨j,hj,h⟩
      have := rel j
      have eq := yi (show y j=y i by omega)
      exact eq ▸ hj
    exact fun hi => ⟨i,hi,(rel i).symm⟩
  choose x hx using Tri286.Parity.opposite_rows r hr
  change ∀ i, y (x i)=i at hx
  have xi : Function.Injective x := Function.LeftInverse.injective hx
  let L (i : ℕ) := r (x i) - x i
  let R (i : ℕ) := i-r i
  have left (i : ℕ) (hi : far r 0 0 i=1) : src r 0 0 (x i)=1 ∧ x i+2*L i=i := by
    have b := far_y (x i)
    rw [hx i,hi] at b
    refine ⟨b.symm,?_⟩
    have u := rel (x i)
    rw [hx i] at u
    dsimp [L]
    simp only [src,add_zero] at b
    split at b <;> omega
  have li : Set.InjOn L {i | far r 0 0 i=1} := by
    intro i hi j hj he
    have e₁ := (left i hi).2
    have e₂ := (left j hj).2
    have h₁ := rel (x i)
    have h₂ := rel (x j)
    rw [hx i] at h₁
    rw [hx j] at h₂
    exact xi (projection_inj_Y r hr _ _ (Or.inl (by omega)))
  have right (i : ℕ) (hi : comp (src r 0 0) i=1) :
      comp (far r 0 0) (y i)=1 ∧ y i+2*R i=i := by
    refine ⟨by rwa [comp,far_y],?_⟩
    have := rel i
    dsimp [R]
    simp only [comp,src,add_zero] at hi
    split at hi <;> omega
  have ri : Set.InjOn R {i | comp (src r 0 0) i=1} := by
    intro i hi j hj he
    have := (right i hi).2
    have := (right j hj).2
    have := rel i
    have := rel j
    exact projection_inj_Y r hr i j (Or.inl (by omega))
  have b := transport _ _ (src_le r 0 0) (far_le r 0 0) x L xi li left c d h w bw
    (fun i hi => phase _ _ (by have := (left i hi).2;omega))
  have k := transport _ _ (fun i => show comp (far r 0 0) i ≤ 1 by unfold comp;omega)
    (fun i => show comp (src r 0 0) i ≤ 1 by unfold comp;omega) y R yi ri right c d h
    (fun i => -w i) (by intro i;rw [abs_neg];exact bw i)
    (fun i hi => congrArg Neg.neg (phase _ _ (by have := (right i hi).2;omega)))
  rw [← e] at b k
  rw [comp_tally _ (src_le r 0 0),comp_tally _ (far_le r 0 0)] at k
  unfold bias gap
  linarith only [b,k,comp_cone _ (src_le r 0 0) n,comp_cone _ (far_le r 0 0) c]

end Tri286.Transport
