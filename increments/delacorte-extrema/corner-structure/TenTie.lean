import Profiles
/- The first layout is the published order-ten witness of the contest,
   as encoded by @Abomination81 and @thehalvo in A261177.R1.
   The second exchanges the printed primes 17 and 41 only. -/
namespace TenTie
open Finset DelacorteRadialBound
abbrev Layout := Label 10 ≃ Cell 10
private def indices : Array (Fin 100) := #[44, 35, 36, 62, 33, 58, 57, 77, 51, 31, 47, 49, 24, 21, 87, 95, 66, 30, 74, 69, 4, 78, 25, 79, 72, 14, 17, 39, 52, 92, 42, 60, 94, 48, 12, 89, 63, 83, 28, 80, 75, 8, 67, 11, 81, 82, 26, 1, 16, 7, 41, 59, 43, 97, 13, 2, 22, 76, 64, 0, 45, 27, 96, 3, 61, 20, 56, 50, 85, 98, 34, 10, 46, 37, 18, 5, 71, 70, 54, 19, 40, 23, 53, 90, 38, 32, 15, 88, 55, 9, 86, 6, 84, 73, 68, 99, 65, 93, 29, 91]
private def inverse : Array (Fin 100) := #[59, 47, 55, 63, 20, 75, 91, 49, 41, 89, 71, 43, 34, 54, 25, 86, 48, 26, 74, 79, 65, 13, 56, 81, 12, 22, 46, 61, 38, 98, 17, 9, 85, 4, 70, 1, 2, 73, 84, 27, 80, 50, 30, 52, 0, 60, 72, 10, 33, 11, 67, 8, 28, 82, 78, 88, 66, 6, 5, 51, 31, 64, 3, 36, 58, 96, 16, 42, 94, 19, 77, 76, 24, 93, 18, 40, 57, 7, 21, 23, 39, 44, 45, 37, 92, 68, 90, 14, 87, 35, 83, 99, 29, 97, 32, 15, 62, 53, 69, 95]
private def loc (i : Fin 100) := indices[i.val]?.getD 0
private def tile (i : Fin 100) := inverse[i.val]?.getD 0

def seats : Equiv.Perm (Fin 100) :=
  ⟨loc,tile,by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩

def contest : Layout := seats.trans (finProdFinEquiv (m:=10) (n:=10)).symm
def other : Layout := (Equiv.swap (16 : Fin 100) 40).trans contest

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem score_one : GridR1.score contest = 593378 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem score_two : GridR1.score other = 593378 := by decide +kernel

theorem agree : ∀ i : Label 10, ¬(i.val+1=1 ∨ Nat.Prime (i.val+1)) →
    other i = contest i := by decide +kernel

theorem pinned17 (v : Label 10) (h : Paired.Profile (16 : Label 10) v) : v=16 :=
  (by decide +kernel : ∀ w : Label 10, 17 ∣ Paired.num w → ¬ 2 ∣ Paired.num w →
    ¬ 3 ∣ Paired.num w → ¬5 ∣ Paired.num w → w=16) v
    ((h 17 (by decide) (by decide)).mp (by decide))
    (fun x => (by decide : ¬ 2 ∣ Paired.num (16 : Label 10)) ((h 2 (by decide) (by decide)).mpr x))
    (fun x => (by decide : ¬ 3 ∣ Paired.num (16 : Label 10)) ((h 3 (by decide) (by decide)).mpr x))
    (fun x => (by decide : ¬ 5 ∣ Paired.num (16 : Label 10)) ((h 5 (by decide) (by decide)).mpr x))

theorem pinned60 (v : Label 10) (h : Paired.Profile (59 : Label 10) v) : v=59 :=
  (by decide +kernel : ∀ w : Label 10, 20 ∣ Paired.num w → 30 ∣ Paired.num w → w=59)
    v ((h 20 (by decide) (by decide)).mp (by decide))
      ((h 30 (by decide) (by decide)).mp (by decide))

theorem nat_form (b : Layout) : (siteScore b : ℤ) = GridR1.score b := by
  rw [unordered,Int.toNat_of_nonneg]
  unfold GridR1.score
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split
    · unfold GridR1.weight GridR1.distSq;positivity
    · exact le_rfl

theorem no_global_move (g : Equiv.Perm (Label 10)) (h : Equiv.Perm (Cell 10))
    (fixed : ∀ b : Layout, siteScore ((g.symm.trans b).trans h) = siteScore b) :
    (g.symm.trans contest).trans h ≠ other := by
  have pr : GridR1.Paired g h := by
    intro b
    rw [← nat_form,← nat_form,fixed]
  obtain ⟨prof,geo⟩ := (profile_classification (by decide : 3 ≤ 10) g h).mp pr
  have p := pinned17 _ (prof 16)
  have q := pinned60 _ (prof 59)
  intro hit
  have cp : h (contest 16) = other 16 := by
    have t := DFunLike.congr_fun hit (g 16)
    rw [Equiv.trans_apply,Equiv.trans_apply,Equiv.symm_apply_apply,p] at t
    exact t
  have cq : h (contest 59) = other 59 := by
    have t := DFunLike.congr_fun hit (g 59)
    rw [Equiv.trans_apply,Equiv.trans_apply,Equiv.symm_apply_apply,q] at t
    exact t
  have eq := geo (contest 16) (contest 59)
  rw [cp,cq] at eq
  have u : GridR1.distSq (contest 16) (contest 59) = 72 := by decide +kernel
  have w : GridR1.distSq (other 16) (other 59) = 74 := by decide +kernel
  omega

theorem two_orbits :
    (OMA.S_oeis_a261177.val 10 (fun s => (contest.symm s).val+1) = 593378) ∧
    (OMA.S_oeis_a261177.val 10 (fun s => (other.symm s).val+1) = 593378) ∧
    (∀ i : Label 10, ¬(i.val+1=1 ∨ Nat.Prime (i.val+1)) → other i = contest i) ∧
    ∀ (g : Equiv.Perm (Label 10)) (h : Equiv.Perm (Cell 10)),
      (∀ b : Layout, siteScore ((g.symm.trans b).trans h) = siteScore b) →
      (g.symm.trans contest).trans h ≠ other := by
  refine ⟨?_,?_,agree,no_global_move⟩
  · change siteScore contest = _
    rw [unordered,score_one]; rfl
  · change siteScore other = _
    rw [unordered,score_two]; rfl

end TenTie
#check TenTie.two_orbits
#print axioms TenTie.score_one
#print axioms TenTie.score_two
#print axioms TenTie.no_global_move
#print axioms TenTie.two_orbits
