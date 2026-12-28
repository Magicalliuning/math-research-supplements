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
import ThabitCheckpoint144034
import ThabitCheckpoint154686
import ThabitCheckpoint158178
import ThabitCheckpoint159039
import ThabitCheckpoint159298
import ThabitCheckpoint160227
import ThabitCheckpoint162399

/-! A continuous exclusion using newly certified proper divisors and Fermat residues. -/
namespace ThabitPrefix169587
open ThabitIntervalSieve

private def additional : List ℕ := [104824, 106360, 107887, 108367, 113471, 122611, 125191, 125971, 126215, 126676, 127168, 129400, 130175, 131779, 134188, 135088, 136336, 137116, 138688, 141391, 143567, 144035, 144211, 144547, 148324, 148579, 150139, 150787, 151807, 154027, 154480, 154687, 158119, 158179, 159040, 159299, 160228, 160387, 161767, 161800, 161851, 162400, 163699, 164884, 167255]

private theorem cover : ThabitPrefix196Refined.remaining.all (fun n => decide (n≤104823 ∨ 169587<n) || additional.contains n) = true := by decide +kernel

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

private theorem at141391 : ¬ Triple 141391 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(24267993276042289,[])) (base:=141391) (width:=1) (by decide +kernel) (by decide) (n:=141391) le_rfl (by decide) hp)

private theorem at143567 : ¬ Triple 143567 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(14460215166699284870478719,[])) (base:=143567) (width:=1) (by decide +kernel) (by decide) (n:=143567) le_rfl (by decide) hp)

private theorem at144211 : ¬ Triple 144211 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(248776365589,[])) (base:=144211) (width:=1) (by decide +kernel) (by decide) (n:=144211) le_rfl (by decide) hp)

private theorem at144547 : ¬ Triple 144547 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(3816594052501,[])) (base:=144547) (width:=1) (by decide +kernel) (by decide) (n:=144547) le_rfl (by decide) hp)

private theorem at148324 : ¬ Triple 148324 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(136286443957,[])) (base:=148324) (width:=1) (by decide +kernel) (by decide) (n:=148324) le_rfl (by decide) hp)

private theorem at148579 : ¬ Triple 148579 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(427062719819,[])) (base:=148579) (width:=1) (by decide +kernel) (by decide) (n:=148579) le_rfl (by decide) hp)

private theorem at150139 : ¬ Triple 150139 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(317369533551557,[])) (base:=150139) (width:=1) (by decide +kernel) (by decide) (n:=150139) le_rfl (by decide) hp)

private theorem at150787 : ¬ Triple 150787 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(5681061223527407,[])) (base:=150787) (width:=1) (by decide +kernel) (by decide) (n:=150787) le_rfl (by decide) hp)

private theorem at151807 : ¬ Triple 151807 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(19710733897,[])) (base:=151807) (width:=1) (by decide +kernel) (by decide) (n:=151807) le_rfl (by decide) hp)

private theorem at154027 : ¬ Triple 154027 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(16100463991039,[])) (base:=154027) (width:=1) (by decide +kernel) (by decide) (n:=154027) le_rfl (by decide) hp)

private theorem at154480 : ¬ Triple 154480 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(57364923083063,[])) (base:=154480) (width:=1) (by decide +kernel) (by decide) (n:=154480) le_rfl (by decide) hp)

private theorem at158119 : ¬ Triple 158119 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(64367259193,[])) (base:=158119) (width:=1) (by decide +kernel) (by decide) (n:=158119) le_rfl (by decide) hp)

private theorem at160387 : ¬ Triple 160387 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(25356060277,[])) (base:=160387) (width:=1) (by decide +kernel) (by decide) (n:=160387) le_rfl (by decide) hp)

private theorem at161767 : ¬ Triple 161767 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(34688553619,[])) (base:=161767) (width:=1) (by decide +kernel) (by decide) (n:=161767) le_rfl (by decide) hp)

private theorem at161800 : ¬ Triple 161800 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(2114227270801,[])) (base:=161800) (width:=1) (by decide +kernel) (by decide) (n:=161800) le_rfl (by decide) hp)

private theorem at161851 : ¬ Triple 161851 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(32962445214521,[])) (base:=161851) (width:=1) (by decide +kernel) (by decide) (n:=161851) le_rfl (by decide) hp)

private theorem at163699 : ¬ Triple 163699 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(75698968699,[])) (base:=163699) (width:=1) (by decide +kernel) (by decide) (n:=163699) le_rfl (by decide) hp)

private theorem at164884 : ¬ Triple 164884 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(6311933166419663,[])) (base:=164884) (width:=1) (by decide +kernel) (by decide) (n:=164884) le_rfl (by decide) hp)

private theorem at167255 : ¬ Triple 167255 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(1403080529621,[])) (base:=167255) (width:=1) (by decide +kernel) (by decide) (n:=167255) le_rfl (by decide) hp)

theorem witness_gt_169587 {n : ℕ} (hn : 7<n) (hp : Triple n) : 169587<n := by
  by_contra! upper
  have low := ThabitPrefix104823.witness_gt_104823 hn hp
  have mem := ThabitPrefix196Refined.candidates (by omega) (by omega) hp
  have h := List.all_eq_true.mp cover n mem
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
  have pr := h.resolve_left (by omega)
  simp only [additional,List.mem_cons,List.not_mem_nil,or_false] at pr
  rcases pr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact at141391 hp
  · exact at143567 hp
  · exact ThabitCheckpoint144034.first_composite hp.1
  · exact at144211 hp
  · exact at144547 hp
  · exact at148324 hp
  · exact at148579 hp
  · exact at150139 hp
  · exact at150787 hp
  · exact at151807 hp
  · exact at154027 hp
  · exact at154480 hp
  · exact ThabitCheckpoint154686.first_composite hp.1
  · exact at158119 hp
  · exact ThabitCheckpoint158178.first_composite hp.1
  · exact ThabitCheckpoint159039.first_composite hp.1
  · exact ThabitCheckpoint159298.first_composite hp.1
  · exact ThabitCheckpoint160227.first_composite hp.1
  · exact at160387 hp
  · exact at161767 hp
  · exact at161800 hp
  · exact at161851 hp
  · exact ThabitCheckpoint162399.first_composite hp.1
  · exact at163699 hp
  · exact at164884 hp
  · exact at167255 hp

#print axioms witness_gt_169587
end ThabitPrefix169587
