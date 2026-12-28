import ThabitBit34Through262144
import ThabitRemaining11Within196608

/-! Combine verified divisor rows, Fermat chains and the smaller interval. -/
namespace ThabitCertified47Through262144
open ThabitIntervalSieve

def remaining : List ℕ := [158179, 159040, 159299, 160228, 162400, 164884, 169588, 172540, 177871, 179207, 179860, 198019, 198139, 199619, 203111, 206068, 209951, 212176, 215459, 215839, 218908, 219667, 221827, 222547, 224671, 224848, 227320, 228907, 230615, 231767, 235300, 236159, 238279, 239047, 239939, 243520, 244987, 247411, 248080, 252208, 253651, 253747, 254899, 256180, 257104, 257251, 257320]
private def excluded : List ℕ := [202891, 210691]

private theorem at202891 : ¬Triple 202891 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(1289319776411,[])) (base:=202891) (width:=1) (by decide +kernel) (by decide) (n:=202891) le_rfl (by decide) hp)

private theorem at210691 : ¬Triple 210691 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(7801639006009,[])) (base:=210691) (width:=1) (by decide +kernel) (by decide) (n:=210691) le_rfl (by decide) hp)

private theorem lower : ThabitRemaining11Within196608.remaining.all remaining.contains=true := by decide +kernel
private theorem upper : ThabitBit34Through262144.remaining.all (fun n => decide (n≤196608) || remaining.contains n || excluded.contains n)=true := by decide +kernel

theorem candidates {n : ℕ} (hn : 7<n) (hi : n≤262144) (hp : Triple n) : n∈remaining := by
  by_cases small : n≤196608
  · exact List.contains_iff_mem.mp (List.all_eq_true.mp lower n (ThabitRemaining11Within196608.candidates hn small hp))
  have h := List.all_eq_true.mp upper n (ThabitBit34Through262144.candidates hn hi hp)
  simp only [decide_eq_false small,Bool.false_or,Bool.or_eq_true,List.contains_iff_mem] at h
  rcases h with done|bad
  · exact done
  exfalso
  simp only [excluded,List.mem_cons,List.not_mem_nil,or_false] at bad
  rcases bad with rfl|rfl
  · exact at202891 hp
  · exact at210691 hp

theorem count : remaining.length=47 ∧ remaining.Nodup := by decide +kernel

#print axioms candidates
#print axioms count
end ThabitCertified47Through262144
