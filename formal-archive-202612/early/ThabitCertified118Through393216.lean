import ThabitCertified122Through393216
import ThabitCertified30Through262144

/-! The lower prefix and a separate sweep over the large divisors of upper-range terms. -/
namespace ThabitCertified118Through393216
open ThabitIntervalSieve (Triple)

def remaining : List ℕ := [160228, 162400, 164884, 169588, 172540, 177871, 179207, 179860, 199619, 203111, 206068, 209951, 212176, 215839, 218908, 219667, 222547, 224671, 224848, 227320, 230615, 243520, 244987, 247411, 248080, 253651, 253747, 254899, 257251, 257320, 263059, 264995, 266311, 267335, 267515, 268411, 269351, 270016, 274240, 276007, 276388, 279751, 280819, 280879, 281519, 281971, 283967, 285460, 287927, 288107, 291376, 293311, 297220, 298144, 298207, 299047, 299299, 299587, 299944, 301715, 302435, 303979, 304267, 305207, 306604, 309259, 310867, 312067, 312688, 312967, 314611, 314728, 316907, 316987, 317008, 317251, 326620, 326707, 334180, 334504, 334951, 336959, 337987, 338239, 338251, 339787, 340775, 341668, 344011, 351328, 352027, 352987, 354151, 356680, 357040, 359476, 360316, 360547, 360976, 362011, 362719, 366379, 366748, 370504, 373219, 373339, 375520, 375820, 377344, 378727, 381199, 383416, 385480, 385847, 386740, 388151, 388687, 391679]
private def rows : List (ℕ × ℕ) := [(329059, 13210874423), (388619, 6938546513)]
private theorem checked : rows.all (fun (n,d) => ThabitArchivedSieve.test n d)=true := by decide +kernel
private theorem low : ThabitCertified30Through262144.remaining.all remaining.contains=true := by decide +kernel
private theorem upper : ThabitCertified122Through393216.remaining.all (fun n => decide (n ≤ 262144) || remaining.contains n || (rows.map Prod.fst).contains n)=true := by decide +kernel

theorem candidates {n : ℕ} (hn : 7<n) (hi : n ≤ 393216) (hp : Triple n) : n∈remaining := by
  by_cases small : n ≤ 262144
  · exact List.contains_iff_mem.mp (List.all_eq_true.mp low n (ThabitCertified30Through262144.candidates hn small hp))
  have mem := List.all_eq_true.mp upper n (ThabitCertified122Through393216.candidates hn hi hp)
  simp only [decide_eq_false small,Bool.false_or,Bool.or_eq_true,List.contains_iff_mem] at mem
  rcases mem with yes|hit
  · exact yes
  obtain ⟨⟨m,d⟩,inRows,rfl⟩ := List.mem_map.mp hit
  exact False.elim (ThabitArchivedSieve.sound (List.all_eq_true.mp checked _ inRows) hp)

theorem count : remaining.length=118 ∧ remaining.Nodup := by decide +kernel

#print axioms candidates
#print axioms count
end ThabitCertified118Through393216
