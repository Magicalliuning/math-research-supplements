import ThabitRemaining15Within196608
import ThabitRange262144
import ThabitArchivedSieve

/-! A continuous necessary list through 262144, with directly tested extra proper divisors. -/
namespace ThabitCandidates262144
open ThabitIntervalSieve (Triple)

def remaining : List ℕ := [141391, 144035, 154027, 154687, 158179, 159040, 159299, 160228, 162400, 164884, 169588, 172540, 177871, 179207, 179860, 198019, 198139, 199619, 202891, 203111, 206068, 206899, 209951, 210691, 212176, 213119, 215459, 215839, 218119, 218908, 219667, 220348, 220679, 221827, 222547, 224671, 224848, 224911, 225640, 227320, 228907, 230615, 231767, 235300, 236159, 237451, 238279, 239047, 239939, 240388, 243520, 244987, 247411, 248080, 252208, 253360, 253651, 253747, 254899, 256180, 257104, 257251, 257320, 261064, 262027]
private def rows : List (ℕ × ℕ) := [(196900, 54390311), (199504, 101850769), (200015, 143403961), (200227, 54106607), (201580, 78099061), (203104, 75610391), (211300, 143111303), (212968, 62360113), (214147, 47044693), (214199, 884102929), (217027, 576521521), (217456, 108534997), (218047, 134994227), (219199, 45324739), (219455, 51882829), (220480, 113355703), (220891, 63628133), (221327, 178537943), (222911, 41380033), (223747, 302073539), (224747, 61613809), (226360, 137351899), (227059, 243955009), (227260, 128225663), (227491, 236449193), (227839, 828068641), (228436, 52464239), (230308, 264338497), (231307, 126782329), (235147, 424641857), (235828, 193029241), (236519, 132877993), (238067, 59300953), (240724, 214547929), (240811, 41254949), (240875, 45104977), (241759, 66941593), (243364, 118099283), (247567, 35892803), (248767, 112594283), (250459, 945808849), (250579, 282502403), (252215, 35361191), (252787, 352578757), (253439, 977986901), (255067, 465356971), (257347, 68655739), (260884, 397862161)]
private theorem valid : rows.all (fun (n,d) => ThabitArchivedSieve.test n d) = true := by decide +kernel
private theorem coverage : (ThabitRemaining15Within196608.remaining ++ ThabitRange262144.remaining).all
    (fun n => remaining.contains n || (rows.map Prod.fst).contains n)=true := by decide +kernel

theorem candidates {n : ℕ} (lo : 7<n) (hi : n≤262144) (hp : Triple n) : n∈remaining := by
  have mem : n∈(ThabitRemaining15Within196608.remaining ++ ThabitRange262144.remaining) := by
    rw [List.mem_append]; by_cases first : n≤196608
    · exact Or.inl (ThabitRemaining15Within196608.candidates lo first hp)
    · exact Or.inr (ThabitRange262144.candidates (by omega) hi hp)
  have cl := List.all_eq_true.mp coverage n mem
  simp only [Bool.or_eq_true,List.contains_iff_mem] at cl
  rcases cl with done|hit
  · exact done
  · obtain ⟨⟨a,d⟩,row,rfl⟩ := List.mem_map.mp hit
    exact False.elim (ThabitArchivedSieve.sound (List.all_eq_true.mp valid _ row) hp)

theorem count : remaining.length=65 ∧ remaining.Nodup := by decide +kernel

#print axioms candidates
#print axioms count
end ThabitCandidates262144
