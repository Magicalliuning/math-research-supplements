import ThabitCertified47Through262144
import ThabitRange327680

/-! A continuous list of all possible exponents through 327680. -/
namespace ThabitThrough327680
open ThabitIntervalSieve (Triple)

def remaining : List ℕ := [158179, 159040, 159299, 160228, 162400, 164884, 169588, 172540, 177871, 179207, 179860, 198019, 198139, 199619, 203111, 206068, 209951, 212176, 215459, 215839, 218908, 219667, 221827, 222547, 224671, 224848, 227320, 228907, 230615, 231767, 235300, 236159, 238279, 239047, 239939, 243520, 244987, 247411, 248080, 252208, 253651, 253747, 254899, 256180, 257104, 257251, 257320, 263059, 264995, 266311, 267335, 267515, 268411, 269351, 270016, 274240, 276007, 276388, 279751, 280819, 280879, 281519, 281971, 283967, 285460, 287927, 288107, 291376, 293311, 297220, 298144, 298207, 299047, 299299, 299587, 299944, 301715, 302435, 303979, 304267, 305207, 306604, 309259, 310867, 312067, 312688, 312967, 314611, 314728, 316907, 316987, 317008, 317251, 326620, 326707]
private theorem lower : ThabitCertified47Through262144.remaining.all remaining.contains=true := by decide +kernel
private theorem upper : ThabitRange327680.remaining.all remaining.contains=true := by decide +kernel

theorem candidates {n : ℕ} (lo : 7<n) (cap : n≤327680) (hp : Triple n) : n∈remaining := by
  apply List.contains_iff_mem.mp
  by_cases small : n≤262144
  · exact List.all_eq_true.mp lower n (ThabitCertified47Through262144.candidates lo small hp)
  · exact List.all_eq_true.mp upper n (ThabitRange327680.candidates (by omega) cap hp)

theorem count : remaining.length=95 ∧ remaining.Nodup := by decide +kernel

#print axioms candidates
#print axioms count
end ThabitThrough327680
