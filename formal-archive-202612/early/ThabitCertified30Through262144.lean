import ThabitBit34Through262144
import ThabitRemaining8Within196608
import ThabitCheckpoint198018
import ThabitCheckpoint198138

/-! Combine verified divisor rows, Fermat chains and the smaller interval. -/
namespace ThabitCertified30Through262144
open ThabitIntervalSieve

def remaining : List ℕ := [160228, 162400, 164884, 169588, 172540, 177871, 179207, 179860, 199619, 203111, 206068, 209951, 212176, 215839, 218908, 219667, 222547, 224671, 224848, 227320, 230615, 243520, 244987, 247411, 248080, 253651, 253747, 254899, 257251, 257320]
private def excluded : List ℕ := [198019, 198139, 202891, 210691, 215459, 221827, 228907, 231767, 235300, 236159, 238279, 239047, 239939, 252208, 256180, 257104]

private theorem at202891 : ¬Triple 202891 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(1289319776411,[])) (base:=202891) (width:=1) (by decide +kernel) (by decide) (n:=202891) le_rfl (by decide) hp)

private theorem at210691 : ¬Triple 210691 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(7801639006009,[])) (base:=210691) (width:=1) (by decide +kernel) (by decide) (n:=210691) le_rfl (by decide) hp)

private theorem at215459 : ¬Triple 215459 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(706809205871,[])) (base:=215459) (width:=1) (by decide +kernel) (by decide) (n:=215459) le_rfl (by decide) hp)

private theorem at221827 : ¬Triple 221827 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(437863169840279,[])) (base:=221827) (width:=1) (by decide +kernel) (by decide) (n:=221827) le_rfl (by decide) hp)

private theorem at228907 : ¬Triple 228907 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(18104370527,[])) (base:=228907) (width:=1) (by decide +kernel) (by decide) (n:=228907) le_rfl (by decide) hp)

private theorem at231767 : ¬Triple 231767 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(29342048951,[])) (base:=231767) (width:=1) (by decide +kernel) (by decide) (n:=231767) le_rfl (by decide) hp)

private theorem at235300 : ¬Triple 235300 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(11209703686015227187103,[])) (base:=235300) (width:=1) (by decide +kernel) (by decide) (n:=235300) le_rfl (by decide) hp)

private theorem at236159 : ¬Triple 236159 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(45755047027,[])) (base:=236159) (width:=1) (by decide +kernel) (by decide) (n:=236159) le_rfl (by decide) hp)

private theorem at238279 : ¬Triple 238279 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(454836189569497,[])) (base:=238279) (width:=1) (by decide +kernel) (by decide) (n:=238279) le_rfl (by decide) hp)

private theorem at239047 : ¬Triple 239047 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(402139329023,[])) (base:=239047) (width:=1) (by decide +kernel) (by decide) (n:=239047) le_rfl (by decide) hp)

private theorem at239939 : ¬Triple 239939 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(41827535647,[])) (base:=239939) (width:=1) (by decide +kernel) (by decide) (n:=239939) le_rfl (by decide) hp)

private theorem at252208 : ¬Triple 252208 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(1307250591481,[])) (base:=252208) (width:=1) (by decide +kernel) (by decide) (n:=252208) le_rfl (by decide) hp)

private theorem at256180 : ¬Triple 256180 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(263996939853279911667601,[])) (base:=256180) (width:=1) (by decide +kernel) (by decide) (n:=256180) le_rfl (by decide) hp)

private theorem at257104 : ¬Triple 257104 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(1238333810473,[])) (base:=257104) (width:=1) (by decide +kernel) (by decide) (n:=257104) le_rfl (by decide) hp)

private theorem lower : ThabitRemaining8Within196608.remaining.all remaining.contains=true := by decide +kernel
private theorem upper : ThabitBit34Through262144.remaining.all (fun n => decide (n≤196608) || remaining.contains n || excluded.contains n)=true := by decide +kernel

theorem candidates {n : ℕ} (hn : 7<n) (hi : n≤262144) (hp : Triple n) : n∈remaining := by
  by_cases small : n≤196608
  · exact List.contains_iff_mem.mp (List.all_eq_true.mp lower n (ThabitRemaining8Within196608.candidates hn small hp))
  have h := List.all_eq_true.mp upper n (ThabitBit34Through262144.candidates hn hi hp)
  simp only [decide_eq_false small,Bool.false_or,Bool.or_eq_true,List.contains_iff_mem] at h
  rcases h with done|bad
  · exact done
  exfalso
  simp only [excluded,List.mem_cons,List.not_mem_nil,or_false] at bad
  rcases bad with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ThabitCheckpoint198018.first_composite hp.1
  · exact ThabitCheckpoint198138.first_composite hp.1
  · exact at202891 hp
  · exact at210691 hp
  · exact at215459 hp
  · exact at221827 hp
  · exact at228907 hp
  · exact at231767 hp
  · exact at235300 hp
  · exact at236159 hp
  · exact at238279 hp
  · exact at239047 hp
  · exact at239939 hp
  · exact at252208 hp
  · exact at256180 hp
  · exact at257104 hp

theorem count : remaining.length=30 ∧ remaining.Nodup := by decide +kernel

#print axioms candidates
#print axioms count
end ThabitCertified30Through262144
