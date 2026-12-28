import ThabitCandidates262144

/-! Refine the continuous list through 262144 by proper factors between the earlier bound and 2^32. -/
namespace ThabitRemaining57Within262144
open ThabitIntervalSieve (Triple)

def remaining : List ℕ := [141391, 144035, 154027, 154687, 158179, 159040, 159299, 160228, 162400, 164884, 169588, 172540, 177871, 179207, 179860, 198019, 198139, 199619, 202891, 203111, 206068, 209951, 210691, 212176, 215459, 215839, 218908, 219667, 220348, 221827, 222547, 224671, 224848, 224911, 227320, 228907, 230615, 231767, 235300, 236159, 238279, 239047, 239939, 243520, 244987, 247411, 248080, 252208, 253360, 253651, 253747, 254899, 256180, 257104, 257251, 257320, 261064]
private def rows : List (ℕ × ℕ) := [(206899, 2764899217), (213119, 2622182683), (218119, 1295644957), (220679, 3632336401), (225640, 3556203601), (237451, 1943440753), (240388, 1536008213), (262027, 4221237539)]
private theorem valid : rows.all (fun (n,d) => ThabitArchivedSieve.test n d) = true := by decide +kernel
private theorem coverage : ThabitCandidates262144.remaining.all
    (fun n => remaining.contains n || (rows.map Prod.fst).contains n)=true := by decide +kernel

theorem candidates {n : ℕ} (lo : 7<n) (hi : n≤262144) (hp : Triple n) : n∈remaining := by
  have mem := ThabitCandidates262144.candidates lo hi hp
  have cl := List.all_eq_true.mp coverage n mem
  simp only [Bool.or_eq_true,List.contains_iff_mem] at cl
  rcases cl with done|hit
  · exact done
  · obtain ⟨⟨a,d⟩,row,rfl⟩ := List.mem_map.mp hit
    exact False.elim (ThabitArchivedSieve.sound (List.all_eq_true.mp valid _ row) hp)

theorem count : remaining.length=57 ∧ remaining.Nodup := by decide +kernel

#print axioms candidates
#print axioms count
end ThabitRemaining57Within262144
