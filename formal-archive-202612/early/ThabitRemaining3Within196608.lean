import ThabitPrefix107886
import ThabitTail196608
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
import ThabitCheckpoint184338
import ThabitCheckpoint184746
import ThabitCheckpoint188979

/-! Remaining exponents after combining the continuous prefix, tail, and individually checked factors. -/
namespace ThabitRemaining3Within196608
open ThabitIntervalSieve

def remaining : List ℕ := [169588, 179207, 179860]
private def resolved : List ℕ := [107887, 108367, 113471, 122611, 125191, 125971, 126215, 126676, 127168, 129400, 130175, 131779, 134188, 135088, 136336, 137116, 138688, 141391, 143567, 144035, 144211, 144547, 148324, 148579, 150139, 150787, 151807, 154027, 154480, 154687, 158119, 158179, 159040, 159299, 160228, 160387, 161767, 161800, 161851, 162400, 163699, 164884, 167255, 172540, 174019, 177871, 184339, 184747, 188980]

set_option exponentiation.threshold 400000
private theorem cover : ThabitPrefix196Refined.remaining.all (fun n => decide (n≤107886 ∨ 191601≤n) || remaining.contains n || resolved.contains n) = true := by decide +kernel

private theorem divisor {n d : ℕ} (h : 7<n) (check : rowTest n 1 (d,[]) = true) : ¬Triple n := by
  intro hp
  exact List.not_mem_nil (row_sound check h (n:=n) le_rfl (by omega) hp)

private theorem at113471 : ¬Triple 113471 := divisor (d:=15010181413) (by decide) (by decide +kernel)
private theorem at126676 : ¬Triple 126676 := divisor (d:=105669978503) (by decide) (by decide +kernel)
private theorem at127168 : ¬Triple 127168 := divisor (d:=99978575761) (by decide) (by decide +kernel)
private theorem at130175 : ¬Triple 130175 := divisor (d:=103481711534568514274092657) (by decide) (by decide +kernel)
private theorem at134188 : ¬Triple 134188 := divisor (d:=2508073616843) (by decide) (by decide +kernel)
private theorem at135088 : ¬Triple 135088 := divisor (d:=18057133537) (by decide) (by decide +kernel)
private theorem at136336 : ¬Triple 136336 := divisor (d:=44462836351) (by decide) (by decide +kernel)
private theorem at137116 : ¬Triple 137116 := divisor (d:=1494740002057) (by decide) (by decide +kernel)
private theorem at138688 : ¬Triple 138688 := divisor (d:=36812212001689) (by decide) (by decide +kernel)
private theorem at141391 : ¬Triple 141391 := divisor (d:=24267993276042289) (by decide) (by decide +kernel)
private theorem at143567 : ¬Triple 143567 := divisor (d:=14460215166699284870478719) (by decide) (by decide +kernel)
private theorem at144211 : ¬Triple 144211 := divisor (d:=248776365589) (by decide) (by decide +kernel)
private theorem at144547 : ¬Triple 144547 := divisor (d:=3816594052501) (by decide) (by decide +kernel)
private theorem at148324 : ¬Triple 148324 := divisor (d:=136286443957) (by decide) (by decide +kernel)
private theorem at148579 : ¬Triple 148579 := divisor (d:=427062719819) (by decide) (by decide +kernel)
private theorem at150139 : ¬Triple 150139 := divisor (d:=317369533551557) (by decide) (by decide +kernel)
private theorem at150787 : ¬Triple 150787 := divisor (d:=5681061223527407) (by decide) (by decide +kernel)
private theorem at151807 : ¬Triple 151807 := divisor (d:=19710733897) (by decide) (by decide +kernel)
private theorem at154027 : ¬Triple 154027 := divisor (d:=16100463991039) (by decide) (by decide +kernel)
private theorem at154480 : ¬Triple 154480 := divisor (d:=57364923083063) (by decide) (by decide +kernel)
private theorem at158119 : ¬Triple 158119 := divisor (d:=64367259193) (by decide) (by decide +kernel)
private theorem at160387 : ¬Triple 160387 := divisor (d:=25356060277) (by decide) (by decide +kernel)
private theorem at161767 : ¬Triple 161767 := divisor (d:=34688553619) (by decide) (by decide +kernel)
private theorem at161800 : ¬Triple 161800 := divisor (d:=2114227270801) (by decide) (by decide +kernel)
private theorem at161851 : ¬Triple 161851 := divisor (d:=32962445214521) (by decide) (by decide +kernel)
private theorem at163699 : ¬Triple 163699 := divisor (d:=75698968699) (by decide) (by decide +kernel)
private theorem at164884 : ¬Triple 164884 := divisor (d:=6311933166419663) (by decide) (by decide +kernel)
private theorem at167255 : ¬Triple 167255 := divisor (d:=1403080529621) (by decide) (by decide +kernel)
private theorem at172540 : ¬Triple 172540 := divisor (d:=736779360337) (by decide) (by decide +kernel)
private theorem at174019 : ¬Triple 174019 := divisor (d:=58238755926508648013) (by decide) (by decide +kernel)
private theorem at177871 : ¬Triple 177871 := divisor (d:=4784081502703) (by decide) (by decide +kernel)

theorem candidates {n : ℕ} (lo : 7<n) (hi : n≤196608) (hp : Triple n) : n∈remaining := by
  have hlow := ThabitPrefix107886.witness_gt_107886 lo hp
  have htail : n<191601 := by by_contra! h; exact ThabitTail196608.no_triple h hi hp
  have mem := ThabitPrefix196Refined.candidates (by omega) hi hp
  have h := List.all_eq_true.mp cover n mem
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
  rcases h with (bound|keep)|bad
  · omega
  · exact keep
  · simp only [resolved,List.mem_cons,List.not_mem_nil,or_false] at bad
    rcases bad with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact False.elim (ThabitCheckpoint107886.first_composite hp.1)
    · exact False.elim (ThabitCheckpoint108366.first_composite hp.1)
    · exact False.elim (at113471 hp)
    · exact False.elim (ThabitCheckpoint122610.first_composite hp.1)
    · exact False.elim (ThabitCheckpoint125190.first_composite hp.1)
    · exact False.elim (ThabitCheckpoint125970.first_composite hp.1)
    · exact False.elim (ThabitCheckpoint126214.first_composite hp.1)
    · exact False.elim (at126676 hp)
    · exact False.elim (at127168 hp)
    · exact False.elim (ThabitCheckpoint129399.first_composite hp.1)
    · exact False.elim (at130175 hp)
    · exact False.elim (ThabitCheckpoint131778.first_composite hp.1)
    · exact False.elim (at134188 hp)
    · exact False.elim (at135088 hp)
    · exact False.elim (at136336 hp)
    · exact False.elim (at137116 hp)
    · exact False.elim (at138688 hp)
    · exact False.elim (at141391 hp)
    · exact False.elim (at143567 hp)
    · exact False.elim (ThabitCheckpoint144034.first_composite hp.1)
    · exact False.elim (at144211 hp)
    · exact False.elim (at144547 hp)
    · exact False.elim (at148324 hp)
    · exact False.elim (at148579 hp)
    · exact False.elim (at150139 hp)
    · exact False.elim (at150787 hp)
    · exact False.elim (at151807 hp)
    · exact False.elim (at154027 hp)
    · exact False.elim (at154480 hp)
    · exact False.elim (ThabitCheckpoint154686.first_composite hp.1)
    · exact False.elim (at158119 hp)
    · exact False.elim (ThabitCheckpoint158178.first_composite hp.1)
    · exact False.elim (ThabitCheckpoint159039.first_composite hp.1)
    · exact False.elim (ThabitCheckpoint159298.first_composite hp.1)
    · exact False.elim (ThabitCheckpoint160227.first_composite hp.1)
    · exact False.elim (at160387 hp)
    · exact False.elim (at161767 hp)
    · exact False.elim (at161800 hp)
    · exact False.elim (at161851 hp)
    · exact False.elim (ThabitCheckpoint162399.first_composite hp.1)
    · exact False.elim (at163699 hp)
    · exact False.elim (at164884 hp)
    · exact False.elim (at167255 hp)
    · exact False.elim (at172540 hp)
    · exact False.elim (at174019 hp)
    · exact False.elim (at177871 hp)
    · exact False.elim (ThabitCheckpoint184338.first_composite hp.1)
    · exact False.elim (ThabitCheckpoint184746.first_composite hp.1)
    · exact False.elim (ThabitCheckpoint188979.first_composite hp.1)

theorem no_triple_above_last {n : ℕ} (lo : 179860<n) (hi : n≤196608) : ¬Triple n := by
  intro hp
  have mem := candidates (by omega) hi hp
  have h : remaining.all (fun n => decide (n≤179860)) = true := by decide +kernel
  have bound := List.all_eq_true.mp h n mem
  simp only [decide_eq_true_eq] at bound; omega

#print axioms candidates
#print axioms no_triple_above_last
end ThabitRemaining3Within196608
