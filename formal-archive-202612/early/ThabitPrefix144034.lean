import ThabitPrefix104823
import ThabitCheckpoint106359
import ThabitCheckpoint107886
import ThabitCheckpoint108366
import ThabitCheckpoint122610
import ThabitCheckpoint125190
import ThabitCheckpoint125970
import ThabitCheckpoint126214
import ThabitCheckpoint129399
import ThabitCheckpoint131778
import ThabitCheckpoint141390

/-! A continuous exclusion using newly certified proper divisors and Fermat residues. -/
namespace ThabitPrefix144034
open ThabitIntervalSieve

private def additional : List ℕ := [104824, 106360, 107887, 108367, 113471, 122611, 125191, 125971, 126215, 126676, 127168, 129400, 130175, 131779, 134188, 135088, 136336, 137116, 138688, 141391, 143567]

private theorem cover : ThabitPrefix196Refined.remaining.all (fun n => decide (n≤104823 ∨ 144034<n) || additional.contains n) = true := by decide +kernel

private theorem at104824 : ¬ Triple 104824 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(14271646927,[])) (base:=104824) (width:=1) (by decide +kernel) (by decide) (n:=104824) le_rfl (by decide) hp)

private theorem at113471 : ¬ Triple 113471 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(15010181413,[])) (base:=113471) (width:=1) (by decide +kernel) (by decide) (n:=113471) le_rfl (by decide) hp)

private theorem at126676 : ¬ Triple 126676 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(105669978503,[])) (base:=126676) (width:=1) (by decide +kernel) (by decide) (n:=126676) le_rfl (by decide) hp)

private theorem at127168 : ¬ Triple 127168 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(99978575761,[])) (base:=127168) (width:=1) (by decide +kernel) (by decide) (n:=127168) le_rfl (by decide) hp)

private theorem at130175 : ¬ Triple 130175 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(103481711534568514274092657,[])) (base:=130175) (width:=1) (by decide +kernel) (by decide) (n:=130175) le_rfl (by decide) hp)

private theorem at134188 : ¬ Triple 134188 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(2508073616843,[])) (base:=134188) (width:=1) (by decide +kernel) (by decide) (n:=134188) le_rfl (by decide) hp)

private theorem at135088 : ¬ Triple 135088 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(18057133537,[])) (base:=135088) (width:=1) (by decide +kernel) (by decide) (n:=135088) le_rfl (by decide) hp)

private theorem at136336 : ¬ Triple 136336 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(44462836351,[])) (base:=136336) (width:=1) (by decide +kernel) (by decide) (n:=136336) le_rfl (by decide) hp)

private theorem at137116 : ¬ Triple 137116 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(1494740002057,[])) (base:=137116) (width:=1) (by decide +kernel) (by decide) (n:=137116) le_rfl (by decide) hp)

private theorem at138688 : ¬ Triple 138688 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(36812212001689,[])) (base:=138688) (width:=1) (by decide +kernel) (by decide) (n:=138688) le_rfl (by decide) hp)

private theorem at143567 : ¬ Triple 143567 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(14460215166699284870478719,[])) (base:=143567) (width:=1) (by decide +kernel) (by decide) (n:=143567) le_rfl (by decide) hp)

theorem witness_gt_144034 {n : ℕ} (hn : 7<n) (hp : Triple n) : 144034<n := by
  by_contra! upper
  have low := ThabitPrefix104823.witness_gt_104823 hn hp
  have mem := ThabitPrefix196Refined.candidates (by omega) (by omega) hp
  have h := List.all_eq_true.mp cover n mem
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
  have pr := h.resolve_left (by omega)
  simp only [additional,List.mem_cons,List.not_mem_nil,or_false] at pr
  rcases pr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact at104824 hp
  · exact ThabitCheckpoint106359.first_composite hp.1
  · exact ThabitCheckpoint107886.first_composite hp.1
  · exact ThabitCheckpoint108366.first_composite hp.1
  · exact at113471 hp
  · exact ThabitCheckpoint122610.first_composite hp.1
  · exact ThabitCheckpoint125190.first_composite hp.1
  · exact ThabitCheckpoint125970.first_composite hp.1
  · exact ThabitCheckpoint126214.first_composite hp.1
  · exact at126676 hp
  · exact at127168 hp
  · exact ThabitCheckpoint129399.first_composite hp.1
  · exact at130175 hp
  · exact ThabitCheckpoint131778.first_composite hp.1
  · exact at134188 hp
  · exact at135088 hp
  · exact at136336 hp
  · exact at137116 hp
  · exact at138688 hp
  · exact ThabitCheckpoint141390.first_composite hp.1
  · exact at143567 hp

#print axioms witness_gt_144034
end ThabitPrefix144034
