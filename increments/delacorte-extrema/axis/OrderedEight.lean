import Profiles
import Forced
namespace DelacorteRadialBound.Eight
open Finset

theorem score_eq (q : Layout) : objective q = 4 * GridR1.score (physical q) := by
  let p := physical q
  let A (i j : Label 8) : ℤ := (Nat.gcd (i.val+1) (j.val+1) : ℤ) * dst (p i) (p j)
  let f (i j : Label 8) : ℤ := if i < j then A i j else 0
  have spl (i j : Label 8) : A i j = f i j + f j i := by
    rcases lt_trichotomy i j with u|u|u
    · simp [f,u,not_lt.mpr u.le]
    · subst j; simp [f,A,dst]
    · simp only [f,if_neg (not_lt.mpr u.le),if_pos u,zero_add]
      unfold A dst;rw [Nat.gcd_comm];ring
  have ordered : (∑ i, ∑ j, A i j) = 2 * (∑ i, ∑ j, f i j) := by
    have t : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := sum_comm
    simp only [spl,sum_add_distrib,t,two_mul]
  have ar := ordered_eq 8 p (fun d _ => group_card _ _)
  have geom (i j : Label 8) :
      (coord 8 (p i).1 - coord 8 (p j).1)^2 + (coord 8 (p i).2 - coord 8 (p j).2)^2 =
      4 * dst (p i) (p j) := by unfold coord dst; ring
  simp only [geom,mul_left_comm _ (4:ℤ),←mul_sum] at ar
  have t : 4 * (∑ i, ∑ j, A i j) = 2 * objective q := by rw [form]; exact ar
  rw [ordered] at t
  change objective q = 4 * (∑ i, ∑ j, f i j)
  linarith

theorem apply_profile {i j : Fin 64} (p : Paired.Profile i j) (q : Layout) :
    objective ((Equiv.swap i j).trans q) = objective q := by
  have fixed := (GridR1.allOrders 8 (by decide) (Equiv.swap i j) (Equiv.refl _)).mpr
    ⟨Paired.fix_swap p,fun _ _ => rfl⟩ (physical q)
  rw [Equiv.symm_swap] at fixed
  rw [score_eq,score_eq]
  exact congrArg ((4:ℤ) * ·) fixed

theorem pair7 : Paired.Profile (6 : Fin 64) 48 := by
  intro d _ h
  exact (by decide +kernel : ∀ r : Fin 33, r.val ∣ 7 ↔ r.val ∣ 49) ⟨d,by omega⟩

theorem pair32 : Paired.Profile (31 : Fin 64) 63 := by
  intro d _ h
  exact (by decide +kernel : ∀ r : Fin 33, r.val ∣ 32 ↔ r.val ∣ 64) ⟨d,by omega⟩

theorem same_seats (q : Layout) (p : tight q) (i j : Fin 64)
    (ok : i=6 ∧ j=48 ∨ i=31 ∧ j=63) : tight ((Equiv.swap i j).trans q) := by
  rcases ok with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa only [tight,residual,Equiv.trans_apply,
      show Equiv.swap (6:Fin 64) 48 59=59 from by decide,
      show Equiv.swap (6:Fin 64) 48 29=29 from by decide,
      show Equiv.swap (6:Fin 64) 48 47=47 from by decide,
      show Equiv.swap (6:Fin 64) 48 35=35 from by decide,
      show Equiv.swap (6:Fin 64) 48 23=23 from by decide,
      show Equiv.swap (6:Fin 64) 48 41=41 from by decide,
      show Equiv.swap (6:Fin 64) 48 11=11 from by decide,
      show Equiv.swap (6:Fin 64) 48 53=53 from by decide,
      show Equiv.swap (6:Fin 64) 48 17=17 from by decide,
      show Equiv.swap (6:Fin 64) 48 62=62 from by decide,
      show Equiv.swap (6:Fin 64) 48 19=19 from by decide,
      show Equiv.swap (6:Fin 64) 48 44=44 from by decide,
      show Equiv.swap (6:Fin 64) 48 39=39 from by decide,
      show Equiv.swap (6:Fin 64) 48 27=27 from by decide,
      show Equiv.swap (6:Fin 64) 48 55=55 from by decide,
      show Equiv.swap (6:Fin 64) 48 15=15 from by decide] using p
  · simpa only [tight,residual,Equiv.trans_apply,
      show Equiv.swap (31:Fin 64) 63 59=59 from by decide,
      show Equiv.swap (31:Fin 64) 63 29=29 from by decide,
      show Equiv.swap (31:Fin 64) 63 47=47 from by decide,
      show Equiv.swap (31:Fin 64) 63 35=35 from by decide,
      show Equiv.swap (31:Fin 64) 63 23=23 from by decide,
      show Equiv.swap (31:Fin 64) 63 41=41 from by decide,
      show Equiv.swap (31:Fin 64) 63 11=11 from by decide,
      show Equiv.swap (31:Fin 64) 63 53=53 from by decide,
      show Equiv.swap (31:Fin 64) 63 17=17 from by decide,
      show Equiv.swap (31:Fin 64) 63 62=62 from by decide,
      show Equiv.swap (31:Fin 64) 63 19=19 from by decide,
      show Equiv.swap (31:Fin 64) 63 44=44 from by decide,
      show Equiv.swap (31:Fin 64) 63 39=39 from by decide,
      show Equiv.swap (31:Fin 64) 63 27=27 from by decide,
      show Equiv.swap (31:Fin 64) 63 55=55 from by decide,
      show Equiv.swap (31:Fin 64) 63 15=15 from by decide] using p

def arranged (q : Layout) := tight q ∧ q 6 < q 48 ∧ q 31 < q 63

theorem canonical8 (q : Layout) (p : tight q) :
    ∃ r, arranged r ∧ objective r = objective q := by
  have first : ∃ s : Layout, tight s ∧ s 6 < s 48 ∧ objective s = objective q := by
    rcases lt_or_gt_of_ne (q.injective.ne (by decide : (6:Fin 64) ≠ 48)) with h|h
    · exact ⟨q,p,h,rfl⟩
    exact ⟨_,same_seats q p 6 48 (.inl ⟨rfl,rfl⟩),by
      simpa only [Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_right] using h,
      apply_profile pair7 q⟩
  obtain ⟨s,a,b,c⟩ := first
  rcases lt_or_gt_of_ne (s.injective.ne (by decide : (31:Fin 64) ≠ 63)) with h|h
  · exact ⟨s,⟨a,b,h⟩,c⟩
  refine ⟨_,⟨same_seats s a 31 63 (.inr ⟨rfl,rfl⟩),?_,?_⟩,(apply_profile pair32 s).trans c⟩
  · simpa only [Equiv.trans_apply,show Equiv.swap (31:Fin 64) 63 6=6 from by decide,
      show Equiv.swap (31:Fin 64) 63 48=48 from by decide] using b
  simpa only [Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_right] using h

theorem ordered_exact :
    (∀ q, inherited q → objective q ≤ 550468) ↔
    (∀ q, arranged q → objective q ≤ 550468) := by
  rw [exact_tight]
  refine ⟨fun h q a => h q a.1,?_⟩
  intro h q a
  obtain ⟨r,b,eq⟩ := canonical8 q a
  exact eq ▸ h r b
end DelacorteRadialBound.Eight
#print axioms DelacorteRadialBound.Eight.score_eq
#print axioms DelacorteRadialBound.Eight.canonical8
#print axioms DelacorteRadialBound.Eight.ordered_exact
