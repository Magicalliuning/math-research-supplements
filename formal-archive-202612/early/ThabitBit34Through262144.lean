import ThabitVerified55Through262144
import ThabitRemaining12Within196608

/-! The preceding candidate list, refined with factors between 2^32 and 2^34. -/
namespace ThabitBit34Through262144
open ThabitIntervalSieve (Triple)

def remaining : List ℕ := [154687, 158179, 159040, 159299, 160228, 162400, 164884, 169588, 172540, 177871, 179207, 179860, 198019, 198139, 199619, 202891, 203111, 206068, 209951, 210691, 212176, 215459, 215839, 218908, 219667, 221827, 222547, 224671, 224848, 227320, 228907, 230615, 231767, 235300, 236159, 238279, 239047, 239939, 243520, 244987, 247411, 248080, 252208, 253651, 253747, 254899, 256180, 257104, 257251, 257320]
def rows : List (ℕ × ℕ) := [(220348, 13200515161), (224911, 8078955191), (253360, 11739947543), (261064, 6132210827)]
private theorem factors : rows.all (fun (n,d) => ThabitArchivedSieve.test n d)=true := by decide +kernel
private theorem lower : ThabitRemaining12Within196608.remaining.all remaining.contains=true := by decide +kernel
private theorem upper : ThabitVerified55Through262144.remaining.all (fun n => decide (n≤196608) ||
    remaining.contains n || (rows.map Prod.fst).contains n)=true := by decide +kernel

theorem candidates {n : ℕ} (hn : 7<n) (hi : n≤262144) (hp : Triple n) : n∈remaining := by
  by_cases small : n≤196608
  · exact List.contains_iff_mem.mp (List.all_eq_true.mp lower n (ThabitRemaining12Within196608.candidates hn small hp))
  have mem := List.all_eq_true.mp upper n (ThabitVerified55Through262144.candidates hn hi hp)
  simp only [decide_eq_false small,Bool.false_or,Bool.or_eq_true,List.contains_iff_mem] at mem
  rcases mem with yes|hit
  · exact yes
  obtain ⟨⟨m,d⟩,inRows,rfl⟩ := List.mem_map.mp hit
  exact False.elim (ThabitArchivedSieve.sound (List.all_eq_true.mp factors _ inRows) hp)

theorem count : remaining.length=50 ∧ remaining.Nodup := by decide +kernel

#print axioms candidates
#print axioms count
end ThabitBit34Through262144
