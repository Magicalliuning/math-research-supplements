import ThabitRemaining13Within196608
import ThabitRemaining57Within262144

/-! Combine the independent certificates below and above exponent 196608. -/
namespace ThabitVerified55Through262144
open ThabitIntervalSieve (Triple)

def remaining : List ℕ := [144035, 154687, 158179, 159040, 159299, 160228, 162400, 164884, 169588, 172540, 177871, 179207, 179860, 198019, 198139, 199619, 202891, 203111, 206068, 209951, 210691, 212176, 215459, 215839, 218908, 219667, 220348, 221827, 222547, 224671, 224848, 224911, 227320, 228907, 230615, 231767, 235300, 236159, 238279, 239047, 239939, 243520, 244987, 247411, 248080, 252208, 253360, 253651, 253747, 254899, 256180, 257104, 257251, 257320, 261064]
private theorem small : ThabitRemaining13Within196608.remaining.all remaining.contains=true := by decide +kernel
private theorem large : ThabitRemaining57Within262144.remaining.all (fun n => decide (n≤196608) || remaining.contains n)=true := by decide +kernel

theorem candidates {n : ℕ} (lo : 7<n) (hi : n≤262144) (hp : Triple n) : n∈remaining := by
  by_cases first : n≤196608
  · exact List.contains_iff_mem.mp (List.all_eq_true.mp small n (ThabitRemaining13Within196608.candidates lo first hp))
  · have row := List.all_eq_true.mp large n (ThabitRemaining57Within262144.candidates lo hi hp)
    simpa only [decide_eq_false first,Bool.false_or,List.contains_iff_mem] using row

theorem count : remaining.length=55 ∧ remaining.Nodup := by decide +kernel

#print axioms candidates
#print axioms count
end ThabitVerified55Through262144
