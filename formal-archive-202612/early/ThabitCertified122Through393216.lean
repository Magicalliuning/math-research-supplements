import ThabitCertified80Through327680
import ThabitRange393216

/-! All exponents still requiring individual certificates through 393216. -/
namespace ThabitCertified122Through393216
open ThabitIntervalSieve (Triple)

def remaining : List ℕ := [160228, 162400, 164884, 169588, 172540, 177871, 179207, 179860, 199619, 203111, 206068, 209951, 212176, 215839, 218908, 219667, 222547, 224671, 224848, 227320, 230615, 243520, 244987, 247411, 248080, 253651, 253747, 254899, 256180, 257104, 257251, 257320, 263059, 264995, 266311, 267335, 267515, 268411, 269351, 270016, 274240, 276007, 276388, 279751, 280819, 280879, 281519, 281971, 283967, 285460, 287927, 288107, 291376, 293311, 297220, 298144, 298207, 299047, 299299, 299587, 299944, 301715, 302435, 303979, 304267, 305207, 306604, 309259, 310867, 312067, 312688, 312967, 314611, 314728, 316907, 316987, 317008, 317251, 326620, 326707, 329059, 334180, 334504, 334951, 336959, 337987, 338239, 338251, 339787, 340775, 341668, 344011, 351328, 352027, 352987, 354151, 356680, 357040, 359476, 360316, 360547, 360976, 362011, 362719, 366379, 366748, 370504, 373219, 373339, 375520, 375820, 377344, 378727, 381199, 383416, 385480, 385847, 386740, 388151, 388619, 388687, 391679]
private theorem lower : ThabitCertified80Through327680.remaining.all remaining.contains=true := by decide +kernel
private theorem upper : ThabitRange393216.remaining.all remaining.contains=true := by decide +kernel

theorem candidates {n : ℕ} (lo : 7 < n) (hi : n ≤ 393216) (hp : Triple n) : n ∈ remaining := by
  apply List.contains_iff_mem.mp
  by_cases small : n≤327680
  · exact List.all_eq_true.mp lower n (ThabitCertified80Through327680.candidates lo small hp)
  · exact List.all_eq_true.mp upper n (ThabitRange393216.candidates (by omega) hi hp)

theorem count : remaining.length=122 ∧ remaining.Nodup := by decide +kernel

#print axioms candidates
#print axioms count
end ThabitCertified122Through393216
